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
def q11EdgeS002G000082F01U : Rat := ((305590528517455149181 : Rat) / 78423583877207845000)
def q11EdgeS002G000082F01LogArgument : Rat := ((93507899534457698461567509049930964970761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082F01AtanArgument : Rat := ((305590528517455149181 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082F01U_exact : q11EdgeS002G000082X + frequencyEdge 1 = q11EdgeS002G000082F01U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 2 + (3 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (305590528517455149181 : Int) * 78423583877207845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G000082X + frequencyEdge 1) = N3.frac (305590528517455149181) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082F01U = N3.frac (305590528517455149181) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305590528517455149181 : Int) * 78423583877207845000 = (305590528517455149181 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X + frequencyEdge 1) = q11EdgeS002G000082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082F01LogArgument_exact : q11EdgeS002G000082F01U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082F01LogArgument := by
  have hBridge1 : q11EdgeS002G000082F01U = N3.frac (305590528517455149181) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305590528517455149181 : Int) * (305590528517455149181 : Int) * (6150258508145454250710873329544025000000 : Int) = (93385571119577568776840946549930964970761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082F01U * q11EdgeS002G000082F01U) = N3.frac (93385571119577568776840946549930964970761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01U ^ 2) = (q11EdgeS002G000082F01U * q11EdgeS002G000082F01U) := pow_two q11EdgeS002G000082F01U
  have hBridge8 : (q11EdgeS002G000082F01U ^ 2) = N3.frac (93385571119577568776840946549930964970761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93385571119577568776840946549930964970761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (93507899534457698461567509049930964970761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082F01U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (93507899534457698461567509049930964970761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082F01LogArgument = N3.frac (93507899534457698461567509049930964970761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93507899534457698461567509049930964970761 : Int) * 6150258508145454250710873329544025000000 = (93507899534457698461567509049930964970761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082F01U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082F01AtanArgument_exact : q11EdgeS002G000082F01U / q11EdgeS002G000082Y = q11EdgeS002G000082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G000082F01U = N3.frac (305590528517455149181) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305590528517455149181 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (305590528517455149181 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082F01U / q11EdgeS002G000082Y) = N3.frac (305590528517455149181) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082F01AtanArgument = N3.frac (305590528517455149181) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305590528517455149181 : Int) * 11060217668750000000 = (305590528517455149181 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082F01U / q11EdgeS002G000082Y) = q11EdgeS002G000082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082F01LogK : Int := 4
def q11EdgeS002G000082F01LogDown : Rat := ((1044803875833 : Rat) / 1099511627776)
def q11EdgeS002G000082F01LogUp : Rat := ((522401937917 : Rat) / 549755813888)
def q11EdgeS002G000082F01LogY : Rat := ((-54707751943 : Rat) / 2144315503609)
theorem q11EdgeS002G000082F01LogK_exact : logRed q11EdgeS002G000082F01LogArgument = q11EdgeS002G000082F01LogK := by
  have hBridge1 : q11EdgeS002G000082F01LogArgument = N3.frac (93507899534457698461567509049930964970761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2104862695308767594454116396059384809159 : Int) * 93507899534457698461567509049930964970761 + (32002116526661165486814441240057102895840 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082F01LogArgument.num = (93507899534457698461567509049930964970761 : Int) ∧ q11EdgeS002G000082F01LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (-2104862695308767594454116396059384809159) (32002116526661165486814441240057102895840) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93507899534457698461567509049930964970761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93507899534457698461567509049930964970761 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93507899534457698461567509049930964970761 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6150258508145454250710873329544025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6150258508145454250710873329544025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6150258508145454250710873329544025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98404136130327268011373973272704400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93507899534457698461567509049930964970761 : Int) * 1 * (98404136130327268011373973272704400000000 : Int) = (93507899534457698461567509049930964970761 : Int) * 6150258508145454250710873329544025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082F01LogArgument / pow2z (4 : Int)) = N3.frac (93507899534457698461567509049930964970761) (98404136130327268011373973272704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98404136130327268011373973272704400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98404136130327268011373973272704399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93507899534457698461567509049930964970761 : Int) * 3 ≤ (4 : Int) * 98404136130327268011373973272704400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113092845917935976660793365941024705087717 rfl
  have hBridge42 : (q11EdgeS002G000082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98404136130327268011373973272704400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98404136130327268011373973272704399999999 rfl
  have hInt45 : (2 : Int) * 98404136130327268011373973272704400000000 ≤ (93507899534457698461567509049930964970761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83715426342718559361954580604384094912283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G000082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G000082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93507899534457698461567509049930964970761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G000082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G000082F01LogDown_exact : rdn (q11EdgeS002G000082F01LogArgument / pow2z q11EdgeS002G000082F01LogK) = q11EdgeS002G000082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogArgument = N3.frac (93507899534457698461567509049930964970761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98404136130327268011373973272704400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93507899534457698461567509049930964970761 : Int) * 1 * (98404136130327268011373973272704400000000 : Int) = (93507899534457698461567509049930964970761 : Int) * 6150258508145454250710873329544025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F01LogArgument / pow2z q11EdgeS002G000082F01LogK) = N3.frac (93507899534457698461567509049930964970761) (98404136130327268011373973272704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98404136130327268011373973272704400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044803875833 : Int) * 98404136130327268011373973272704400000000 ≤ (93507899534457698461567509049930964970761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82176603882977249060697969715098155457536 rfl
  have hInt18 : (93507899534457698461567509049930964970761 : Int) * 1099511627776 < ((1044803875833 : Int)+1) * 98404136130327268011373973272704400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16227532247350018950676003557606244542463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082F01LogArgument / pow2z q11EdgeS002G000082F01LogK)) = N3.frac (1044803875833) 1099511627776 := root129_rdn_cert (1044803875833 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F01LogDown = N3.frac (1044803875833) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044803875833 : Int) * 1099511627776 = (1044803875833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082F01LogArgument / pow2z q11EdgeS002G000082F01LogK)) = q11EdgeS002G000082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F01LogUp_exact : rup (q11EdgeS002G000082F01LogArgument / pow2z q11EdgeS002G000082F01LogK) = q11EdgeS002G000082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G000082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogArgument = N3.frac (93507899534457698461567509049930964970761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98404136130327268011373973272704400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93507899534457698461567509049930964970761 : Int) * 1 * (98404136130327268011373973272704400000000 : Int) = (93507899534457698461567509049930964970761 : Int) * 6150258508145454250710873329544025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F01LogArgument / pow2z q11EdgeS002G000082F01LogK) = N3.frac (93507899534457698461567509049930964970761) (98404136130327268011373973272704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98404136130327268011373973272704400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044803875834 : Int)-1) * 98404136130327268011373973272704400000000 < (93507899534457698461567509049930964970761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82176603882977249060697969715098155457535 rfl
  have hInt18 : (93507899534457698461567509049930964970761 : Int) * 1099511627776 ≤ (1044803875834 : Int) * 98404136130327268011373973272704400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16227532247350018950676003557606244542464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082F01LogArgument / pow2z q11EdgeS002G000082F01LogK)) = N3.frac (1044803875834) 1099511627776 := root129_rup_cert (1044803875834 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F01LogUp = N3.frac (522401937917) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044803875834 : Int) * 549755813888 = (522401937917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082F01LogArgument / pow2z q11EdgeS002G000082F01LogK)) = q11EdgeS002G000082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F01LogY_exact : logCoordinate q11EdgeS002G000082F01LogDown = q11EdgeS002G000082F01LogY := by
  have hBridge1 : q11EdgeS002G000082F01LogDown = N3.frac (1044803875833) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1044803875833 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-54707751943 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082F01LogDown - (1 : Rat)) = N3.frac (-54707751943) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1044803875833 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2144315503609 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082F01LogDown + (1 : Rat)) = N3.frac (2144315503609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-54707751943 : Int) * 1099511627776 * (2144315503609 : Int) = (-54707751943 : Int) * 1099511627776 * (2144315503609 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082F01LogDown - (1 : Rat)) / (q11EdgeS002G000082F01LogDown + (1 : Rat))) = N3.frac (-54707751943) (2144315503609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082F01LogDown = ((q11EdgeS002G000082F01LogDown - (1 : Rat)) / (q11EdgeS002G000082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082F01LogDown = N3.frac (-54707751943) (2144315503609) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt23 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-54707751943 : Int) * 2144315503609 = (-54707751943 : Int) * 2144315503609 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082F01LogDown = q11EdgeS002G000082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082F01LogH0 : Rat := ((7123351092488779290187081480769292520766261752508690925231275182131343766208752073766724356599441848413464494047033152392971948 : Rat) / 7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465)
def q11EdgeS002G000082F01LogH1 : Rat := ((516489059396389058243869568183128141769577755803442018340008927865665684361868935365988232814394079267 : Rat) / 1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265)
def q11EdgeS002G000082F01LogH2 : Rat := ((67401152430523099278112342777526600375458200761008401976312491932268110171488 : Rat) / 336849069868177975058964941553385389590974675101346336942004390730425865799065)
def q11EdgeS002G000082F01LogH3 : Rat := ((2094160026247734933631014455745629274599218058326415 : Rat) / 14651698625463473647464350379974171977919722283463573)
def q11EdgeS002G000082F01LogH4 : Rat := ((50605915212301023594750932 : Rat) / 455210808922774009910463219)
def q11EdgeS002G000082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F01LogP1 : Rat := ((2992938122656820275249 : Rat) / 4598088979017919292024881)
def q11EdgeS002G000082F01LogP2 : Rat := ((8957678606052531766621943158734172122012001 : Rat) / 21142422258966051439342496940799670963809123064161)
def q11EdgeS002G000082F01LogP3 : Rat := ((26809777790562027186558323393798541944522364566004186908501263249 : Rat) / 97214738778694942296959579091886115322070613304861857703320170484971389841)
def q11EdgeS002G000082F01LogP4 : Rat := ((80240006009331228600012289832786733618283708130831967392145951136417920483272388024001 : Rat) / 447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921)
def q11EdgeS002G000082F01LogP5 : Rat := ((240153372947539784635103823540531833674774052836165105657679972670011913084553516306728008868287868038251249 : Rat) / 2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401)
def q11EdgeS002G000082F01LogP6 : Rat := ((718764185179312932067450924683825811565379057171912545540761506079683307684782850503860408017908737817234067818465953028798036001 : Rat) / 9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281)
theorem q11EdgeS002G000082F01LogH6_exact : hsum (q11EdgeS002G000082F01LogY ^ 2) 6 0 = q11EdgeS002G000082F01LogH6 := by
  have hBridge1 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt2 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge6 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge8 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082F01LogH5_exact : hsum (q11EdgeS002G000082F01LogY ^ 2) 5 1 = q11EdgeS002G000082F01LogH5 := by
  have hBridge1 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt2 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge6 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge8 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2992938122656820275249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4598088979017919292024881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH6)) = q11EdgeS002G000082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 5 0 q11EdgeS002G000082F01LogH6 q11EdgeS002G000082F01LogH5 q11EdgeS002G000082F01LogH6_exact hBridge32
theorem q11EdgeS002G000082F01LogH4_exact : hsum (q11EdgeS002G000082F01LogY ^ 2) 4 2 = q11EdgeS002G000082F01LogH4 := by
  have hBridge1 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt2 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge6 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge8 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogH4 = N3.frac (50605915212301023594750932) (455210808922774009910463219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50578978769197112212273691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2992938122656820275249 : Int) * (1 : Int) * (50578978769197112212273691 : Int) = (2992938122656820275249 : Int) * 4598088979017919292024881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH5) = N3.frac (2992938122656820275249) (50578978769197112212273691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50578978769197112212273691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455210808922774009910463219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50578978769197112212273691 + (2992938122656820275249 : Int) * 9) * (455210808922774009910463219 : Int) = (50605915212301023594750932 : Int) * 9 * 50578978769197112212273691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH5)) = N3.frac (50605915212301023594750932) (455210808922774009910463219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455210808922774009910463219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455210808922774009910463219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50605915212301023594750932 : Int) * 455210808922774009910463219 = (50605915212301023594750932 : Int) * 455210808922774009910463219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH5)) = q11EdgeS002G000082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 4 1 q11EdgeS002G000082F01LogH5 q11EdgeS002G000082F01LogH4 q11EdgeS002G000082F01LogH5_exact hBridge32
theorem q11EdgeS002G000082F01LogH3_exact : hsum (q11EdgeS002G000082F01LogY ^ 2) 3 3 = q11EdgeS002G000082F01LogH3 := by
  have hBridge1 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt2 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge6 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge8 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogH3 = N3.frac (2094160026247734933631014455745629274599218058326415) (14651698625463473647464350379974171977919722283463573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F01LogH4 = N3.frac (50605915212301023594750932) (455210808922774009910463219) := rfl
  have hInt19 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455210808922774009910463219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2093099803637639092494907197139167425417103183351939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2992938122656820275249 : Int) * (50605915212301023594750932 : Int) * (2093099803637639092494907197139167425417103183351939 : Int) = (151460372870834448015322658065978454587839282068 : Int) * 4598088979017919292024881 * 455210808922774009910463219 := rfl
  have hBridge23 : ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH4) = N3.frac (151460372870834448015322658065978454587839282068) (2093099803637639092494907197139167425417103183351939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2093099803637639092494907197139167425417103183351939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14651698625463473647464350379974171977919722283463573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2093099803637639092494907197139167425417103183351939 + (151460372870834448015322658065978454587839282068 : Int) * 7) * (14651698625463473647464350379974171977919722283463573 : Int) = (2094160026247734933631014455745629274599218058326415 : Int) * 7 * 2093099803637639092494907197139167425417103183351939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH4)) = N3.frac (2094160026247734933631014455745629274599218058326415) (14651698625463473647464350379974171977919722283463573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14651698625463473647464350379974171977919722283463573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14651698625463473647464350379974171977919722283463573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2094160026247734933631014455745629274599218058326415 : Int) * 14651698625463473647464350379974171977919722283463573 = (2094160026247734933631014455745629274599218058326415 : Int) * 14651698625463473647464350379974171977919722283463573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH4)) = q11EdgeS002G000082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 3 2 q11EdgeS002G000082F01LogH4 q11EdgeS002G000082F01LogH3 q11EdgeS002G000082F01LogH4_exact hBridge32
theorem q11EdgeS002G000082F01LogH2_exact : hsum (q11EdgeS002G000082F01LogY ^ 2) 2 4 = q11EdgeS002G000082F01LogH2 := by
  have hBridge1 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt2 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge6 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge8 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogH2 = N3.frac (67401152430523099278112342777526600375458200761008401976312491932268110171488) (336849069868177975058964941553385389590974675101346336942004390730425865799065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F01LogH3 = N3.frac (2094160026247734933631014455745629274599218058326415) (14651698625463473647464350379974171977919722283463573) := rfl
  have hInt19 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14651698625463473647464350379974171977919722283463573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67369813973635595011792988310677077918194935020269267388400878146085173159813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2992938122656820275249 : Int) * (2094160026247734933631014455745629274599218058326415 : Int) * (67369813973635595011792988310677077918194935020269267388400878146085173159813 : Int) = (6267691377500853263870893369904491452653148147826917582322757236587402335 : Int) * 4598088979017919292024881 * 14651698625463473647464350379974171977919722283463573 := rfl
  have hBridge23 : ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH3) = N3.frac (6267691377500853263870893369904491452653148147826917582322757236587402335) (67369813973635595011792988310677077918194935020269267388400878146085173159813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67369813973635595011792988310677077918194935020269267388400878146085173159813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (336849069868177975058964941553385389590974675101346336942004390730425865799065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67369813973635595011792988310677077918194935020269267388400878146085173159813 + (6267691377500853263870893369904491452653148147826917582322757236587402335 : Int) * 5) * (336849069868177975058964941553385389590974675101346336942004390730425865799065 : Int) = (67401152430523099278112342777526600375458200761008401976312491932268110171488 : Int) * 5 * 67369813973635595011792988310677077918194935020269267388400878146085173159813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH3)) = N3.frac (67401152430523099278112342777526600375458200761008401976312491932268110171488) (336849069868177975058964941553385389590974675101346336942004390730425865799065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (336849069868177975058964941553385389590974675101346336942004390730425865799065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (336849069868177975058964941553385389590974675101346336942004390730425865799065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67401152430523099278112342777526600375458200761008401976312491932268110171488 : Int) * 336849069868177975058964941553385389590974675101346336942004390730425865799065 = (67401152430523099278112342777526600375458200761008401976312491932268110171488 : Int) * 336849069868177975058964941553385389590974675101346336942004390730425865799065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH3)) = q11EdgeS002G000082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 2 3 q11EdgeS002G000082F01LogH3 q11EdgeS002G000082F01LogH2 q11EdgeS002G000082F01LogH3_exact hBridge32
theorem q11EdgeS002G000082F01LogH1_exact : hsum (q11EdgeS002G000082F01LogY ^ 2) 1 5 = q11EdgeS002G000082F01LogH1 := by
  have hBridge1 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt2 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge6 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge8 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogH1 = N3.frac (516489059396389058243869568183128141769577755803442018340008927865665684361868935365988232814394079267) (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F01LogH2 = N3.frac (67401152430523099278112342777526600375458200761008401976312491932268110171488) (336849069868177975058964941553385389590974675101346336942004390730425865799065) := rfl
  have hInt19 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (336849069868177975058964941553385389590974675101346336942004390730425865799065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2992938122656820275249 : Int) * (67401152430523099278112342777526600375458200761008401976312491932268110171488 : Int) * (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 : Int) = (201727478620315983722569098314493029317047621105179139605545637941785875386131824653237804751900512 : Int) * 4598088979017919292024881 * 336849069868177975058964941553385389590974675101346336942004390730425865799065 := rfl
  have hBridge23 : ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH2) = N3.frac (201727478620315983722569098314493029317047621105179139605545637941785875386131824653237804751900512) (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 + (201727478620315983722569098314493029317047621105179139605545637941785875386131824653237804751900512 : Int) * 3) * (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 : Int) = (516489059396389058243869568183128141769577755803442018340008927865665684361868935365988232814394079267 : Int) * 3 * 1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH2)) = N3.frac (516489059396389058243869568183128141769577755803442018340008927865665684361868935365988232814394079267) (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (516489059396389058243869568183128141769577755803442018340008927865665684361868935365988232814394079267 : Int) * 1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 = (516489059396389058243869568183128141769577755803442018340008927865665684361868935365988232814394079267 : Int) * 1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH2)) = q11EdgeS002G000082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 1 4 q11EdgeS002G000082F01LogH2 q11EdgeS002G000082F01LogH1 q11EdgeS002G000082F01LogH2_exact hBridge32
theorem q11EdgeS002G000082F01LogH0_exact : hsum (q11EdgeS002G000082F01LogY ^ 2) 0 6 = q11EdgeS002G000082F01LogH0 := by
  have hBridge1 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt2 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge6 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge8 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F01LogH0 = N3.frac (7123351092488779290187081480769292520766261752508690925231275182131343766208752073766724356599441848413464494047033152392971948) (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F01LogH1 = N3.frac (516489059396389058243869568183128141769577755803442018340008927865665684361868935365988232814394079267) (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265) := rfl
  have hInt19 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2992938122656820275249 : Int) * (516489059396389058243869568183128141769577755803442018340008927865665684361868935365988232814394079267 : Int) * (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 : Int) = (1545819795802615607717588974443392795054086804102260311007760371657195691703700700723596913240762371799339529647306864162483 : Int) * 4598088979017919292024881 * 1548861995753306226780440997254440946220782124547010517601210146683171695459448410624004985028926536265 := rfl
  have hBridge23 : ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH1) = N3.frac (1545819795802615607717588974443392795054086804102260311007760371657195691703700700723596913240762371799339529647306864162483) (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 + (1545819795802615607717588974443392795054086804102260311007760371657195691703700700723596913240762371799339529647306864162483 : Int) * 1) * (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 : Int) = (7123351092488779290187081480769292520766261752508690925231275182131343766208752073766724356599441848413464494047033152392971948 : Int) * 1 * 7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH1)) = N3.frac (7123351092488779290187081480769292520766261752508690925231275182131343766208752073766724356599441848413464494047033152392971948) (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7123351092488779290187081480769292520766261752508690925231275182131343766208752073766724356599441848413464494047033152392971948 : Int) * 7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 = (7123351092488779290187081480769292520766261752508690925231275182131343766208752073766724356599441848413464494047033152392971948 : Int) * 7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F01LogY ^ 2) * q11EdgeS002G000082F01LogH1)) = q11EdgeS002G000082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 0 5 q11EdgeS002G000082F01LogH1 q11EdgeS002G000082F01LogH0 q11EdgeS002G000082F01LogH1_exact hBridge32
theorem q11EdgeS002G000082F01LogP0_exact : (q11EdgeS002G000082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F01LogP0 := by
  have hBridge1 : q11EdgeS002G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082F01LogP1_exact : (q11EdgeS002G000082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F01LogP1 := by
  have hBridge1 : q11EdgeS002G000082F01LogP1 = N3.frac (2992938122656820275249) (4598088979017919292024881) := rfl
  have hBridge2 : q11EdgeS002G000082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt4 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge8 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge10 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2992938122656820275249 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 1 * 4598088979017919292024881 := rfl
  have hBridge15 : (q11EdgeS002G000082F01LogP0 * (q11EdgeS002G000082F01LogY ^ 2)) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2992938122656820275249 : Int) * 4598088979017919292024881 = (2992938122656820275249 : Int) * 4598088979017919292024881 := rfl
  have hBridge19 : (q11EdgeS002G000082F01LogP0 * (q11EdgeS002G000082F01LogY ^ 2)) = q11EdgeS002G000082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 0 q11EdgeS002G000082F01LogP0 q11EdgeS002G000082F01LogP1 q11EdgeS002G000082F01LogP0_exact hBridge19
theorem q11EdgeS002G000082F01LogP2_exact : (q11EdgeS002G000082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F01LogP2 := by
  have hBridge1 : q11EdgeS002G000082F01LogP2 = N3.frac (8957678606052531766621943158734172122012001) (21142422258966051439342496940799670963809123064161) := rfl
  have hBridge2 : q11EdgeS002G000082F01LogP1 = N3.frac (2992938122656820275249) (4598088979017919292024881) := rfl
  have hBridge3 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt4 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge8 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge10 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge9.trans hBridge8
  have hInt11 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21142422258966051439342496940799670963809123064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2992938122656820275249 : Int) * (2992938122656820275249 : Int) * (21142422258966051439342496940799670963809123064161 : Int) = (8957678606052531766621943158734172122012001 : Int) * 4598088979017919292024881 * 4598088979017919292024881 := rfl
  have hBridge15 : (q11EdgeS002G000082F01LogP1 * (q11EdgeS002G000082F01LogY ^ 2)) = N3.frac (8957678606052531766621943158734172122012001) (21142422258966051439342496940799670963809123064161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21142422258966051439342496940799670963809123064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21142422258966051439342496940799670963809123064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8957678606052531766621943158734172122012001 : Int) * 21142422258966051439342496940799670963809123064161 = (8957678606052531766621943158734172122012001 : Int) * 21142422258966051439342496940799670963809123064161 := rfl
  have hBridge19 : (q11EdgeS002G000082F01LogP1 * (q11EdgeS002G000082F01LogY ^ 2)) = q11EdgeS002G000082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 1 q11EdgeS002G000082F01LogP1 q11EdgeS002G000082F01LogP2 q11EdgeS002G000082F01LogP1_exact hBridge19
theorem q11EdgeS002G000082F01LogP3_exact : (q11EdgeS002G000082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F01LogP3 := by
  have hBridge1 : q11EdgeS002G000082F01LogP3 = N3.frac (26809777790562027186558323393798541944522364566004186908501263249) (97214738778694942296959579091886115322070613304861857703320170484971389841) := rfl
  have hBridge2 : q11EdgeS002G000082F01LogP2 = N3.frac (8957678606052531766621943158734172122012001) (21142422258966051439342496940799670963809123064161) := rfl
  have hBridge3 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt4 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge8 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge10 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge9.trans hBridge8
  have hInt11 : (21142422258966051439342496940799670963809123064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97214738778694942296959579091886115322070613304861857703320170484971389841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8957678606052531766621943158734172122012001 : Int) * (2992938122656820275249 : Int) * (97214738778694942296959579091886115322070613304861857703320170484971389841 : Int) = (26809777790562027186558323393798541944522364566004186908501263249 : Int) * 21142422258966051439342496940799670963809123064161 * 4598088979017919292024881 := rfl
  have hBridge15 : (q11EdgeS002G000082F01LogP2 * (q11EdgeS002G000082F01LogY ^ 2)) = N3.frac (26809777790562027186558323393798541944522364566004186908501263249) (97214738778694942296959579091886115322070613304861857703320170484971389841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97214738778694942296959579091886115322070613304861857703320170484971389841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97214738778694942296959579091886115322070613304861857703320170484971389841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26809777790562027186558323393798541944522364566004186908501263249 : Int) * 97214738778694942296959579091886115322070613304861857703320170484971389841 = (26809777790562027186558323393798541944522364566004186908501263249 : Int) * 97214738778694942296959579091886115322070613304861857703320170484971389841 := rfl
  have hBridge19 : (q11EdgeS002G000082F01LogP2 * (q11EdgeS002G000082F01LogY ^ 2)) = q11EdgeS002G000082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 2 q11EdgeS002G000082F01LogP2 q11EdgeS002G000082F01LogP3 q11EdgeS002G000082F01LogP2_exact hBridge19
theorem q11EdgeS002G000082F01LogP4_exact : (q11EdgeS002G000082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F01LogP4 := by
  have hBridge1 : q11EdgeS002G000082F01LogP4 = N3.frac (80240006009331228600012289832786733618283708130831967392145951136417920483272388024001) (447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921) := rfl
  have hBridge2 : q11EdgeS002G000082F01LogP3 = N3.frac (26809777790562027186558323393798541944522364566004186908501263249) (97214738778694942296959579091886115322070613304861857703320170484971389841) := rfl
  have hBridge3 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt4 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge8 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge10 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge9.trans hBridge8
  have hInt11 : (97214738778694942296959579091886115322070613304861857703320170484971389841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26809777790562027186558323393798541944522364566004186908501263249 : Int) * (2992938122656820275249 : Int) * (447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921 : Int) = (80240006009331228600012289832786733618283708130831967392145951136417920483272388024001 : Int) * 97214738778694942296959579091886115322070613304861857703320170484971389841 * 4598088979017919292024881 := rfl
  have hBridge15 : (q11EdgeS002G000082F01LogP3 * (q11EdgeS002G000082F01LogY ^ 2)) = N3.frac (80240006009331228600012289832786733618283708130831967392145951136417920483272388024001) (447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80240006009331228600012289832786733618283708130831967392145951136417920483272388024001 : Int) * 447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921 = (80240006009331228600012289832786733618283708130831967392145951136417920483272388024001 : Int) * 447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921 := rfl
  have hBridge19 : (q11EdgeS002G000082F01LogP3 * (q11EdgeS002G000082F01LogY ^ 2)) = q11EdgeS002G000082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 3 q11EdgeS002G000082F01LogP3 q11EdgeS002G000082F01LogP4 q11EdgeS002G000082F01LogP3_exact hBridge19
theorem q11EdgeS002G000082F01LogP5_exact : (q11EdgeS002G000082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F01LogP5 := by
  have hBridge1 : q11EdgeS002G000082F01LogP5 = N3.frac (240153372947539784635103823540531833674774052836165105657679972670011913084553516306728008868287868038251249) (2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401) := rfl
  have hBridge2 : q11EdgeS002G000082F01LogP4 = N3.frac (80240006009331228600012289832786733618283708130831967392145951136417920483272388024001) (447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921) := rfl
  have hBridge3 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt4 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge8 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge10 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge9.trans hBridge8
  have hInt11 : (447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80240006009331228600012289832786733618283708130831967392145951136417920483272388024001 : Int) * (2992938122656820275249 : Int) * (2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401 : Int) = (240153372947539784635103823540531833674774052836165105657679972670011913084553516306728008868287868038251249 : Int) * 447002018976423153471988743796375453454771175915443150822860071192834544144140955447043285722633921 * 4598088979017919292024881 := rfl
  have hBridge15 : (q11EdgeS002G000082F01LogP4 * (q11EdgeS002G000082F01LogY ^ 2)) = N3.frac (240153372947539784635103823540531833674774052836165105657679972670011913084553516306728008868287868038251249) (2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240153372947539784635103823540531833674774052836165105657679972670011913084553516306728008868287868038251249 : Int) * 2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401 = (240153372947539784635103823540531833674774052836165105657679972670011913084553516306728008868287868038251249 : Int) * 2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401 := rfl
  have hBridge19 : (q11EdgeS002G000082F01LogP4 * (q11EdgeS002G000082F01LogY ^ 2)) = q11EdgeS002G000082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 4 q11EdgeS002G000082F01LogP4 q11EdgeS002G000082F01LogP5 q11EdgeS002G000082F01LogP4_exact hBridge19
theorem q11EdgeS002G000082F01LogP6_exact : (q11EdgeS002G000082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F01LogP6 := by
  have hBridge1 : q11EdgeS002G000082F01LogP6 = N3.frac (718764185179312932067450924683825811565379057171912545540761506079683307684782850503860408017908737817234067818465953028798036001) (9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281) := rfl
  have hBridge2 : q11EdgeS002G000082F01LogP5 = N3.frac (240153372947539784635103823540531833674774052836165105657679972670011913084553516306728008868287868038251249) (2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401) := rfl
  have hBridge3 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hInt4 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge8 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge10 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge9.trans hBridge8
  have hInt11 : (2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (240153372947539784635103823540531833674774052836165105657679972670011913084553516306728008868287868038251249 : Int) * (2992938122656820275249 : Int) * (9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281 : Int) = (718764185179312932067450924683825811565379057171912545540761506079683307684782850503860408017908737817234067818465953028798036001 : Int) * 2055355057054250122533726952898946357278847811170155458851448029367874912126132286599134418379856013287637851231568786588401 * 4598088979017919292024881 := rfl
  have hBridge15 : (q11EdgeS002G000082F01LogP5 * (q11EdgeS002G000082F01LogY ^ 2)) = N3.frac (718764185179312932067450924683825811565379057171912545540761506079683307684782850503860408017908737817234067818465953028798036001) (9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (718764185179312932067450924683825811565379057171912545540761506079683307684782850503860408017908737817234067818465953028798036001 : Int) * 9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281 = (718764185179312932067450924683825811565379057171912545540761506079683307684782850503860408017908737817234067818465953028798036001 : Int) * 9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281 := rfl
  have hBridge19 : (q11EdgeS002G000082F01LogP5 * (q11EdgeS002G000082F01LogY ^ 2)) = q11EdgeS002G000082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01LogY ^ 2) 5 q11EdgeS002G000082F01LogP5 q11EdgeS002G000082F01LogP6 q11EdgeS002G000082F01LogP5_exact hBridge19
def q11EdgeS002G000082F01LogPositive : QI := ⟨((2992377855131 : Rat) / 1099511627776), ((2992377855133 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082F01LogPositive_exact : logPos q11EdgeS002G000082F01LogArgument q11EdgeS002G000082F01LogK = q11EdgeS002G000082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082F01LogArgument q11EdgeS002G000082F01LogK q11EdgeS002G000082F01LogDown q11EdgeS002G000082F01LogUp q11EdgeS002G000082F01LogY q11EdgeS002G000082F01LogH0 q11EdgeS002G000082F01LogP6 q11EdgeS002G000082F01LogPositive
    q11EdgeS002G000082F01LogDown_exact q11EdgeS002G000082F01LogUp_exact q11EdgeS002G000082F01LogY_exact q11EdgeS002G000082F01LogH0_exact q11EdgeS002G000082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F01LogDown = N3.frac (1044803875833) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082F01LogUp = N3.frac (522401937917) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082F01LogY = N3.frac (-54707751943) (2144315503609) := rfl
  have hBridge7 : q11EdgeS002G000082F01LogH0 = N3.frac (7123351092488779290187081480769292520766261752508690925231275182131343766208752073766724356599441848413464494047033152392971948) (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465) := rfl
  have hBridge8 : q11EdgeS002G000082F01LogP6 = N3.frac (718764185179312932067450924683825811565379057171912545540761506079683307684782850503860408017908737817234067818465953028798036001) (9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1044803875833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044803875832 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2144315503609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2144315503608 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-54707751943 : Int) * 1 < (0 : Int) * 2144315503609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54707751942 rfl
  have hBridge16 : q11EdgeS002G000082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082F01LogY) = N3.frac (54707751943) (2144315503609) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-54707751943) (2144315503609))
  have hInt18 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-54707751943 : Int) * (7123351092488779290187081480769292520766261752508690925231275182131343766208752073766724356599441848413464494047033152392971948 : Int) * (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 : Int) = (-389702524570774187918430467713055580037685824239653921089207762569613700807007794007216793748498539655257223641563089876212026187741494964 : Int) * 2144315503609 * 7121805272692976674579363891794849127971207665704588664920267421759686570517048373066000759686201086041665154517385845528809465 := rfl
  have hBridge22 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0) = N3.frac (-389702524570774187918430467713055580037685824239653921089207762569613700807007794007216793748498539655257223641563089876212026187741494964) (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-389702524570774187918430467713055580037685824239653921089207762569613700807007794007216793748498539655257223641563089876212026187741494964 : Int) * (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 : Int) = (-779405049141548375836860935426111160075371648479307842178415525139227401614015588014433587496997079310514447283126179752424052375482989928 : Int) * 1 * 15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) = N3.frac (-779405049141548375836860935426111160075371648479307842178415525139227401614015588014433587496997079310514447283126179752424052375482989928) (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20265294186049007106432130760976865699941491894741253854300502313583581133297020197336181696485876796699593901136498305531424126342246915994770675952243756559129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54707751943 : Int) * (718764185179312932067450924683825811565379057171912545540761506079683307684782850503860408017908737817234067818465953028798036001 : Int) * (20265294186049007106432130760976865699941491894741253854300502313583581133297020197336181696485876796699593901136498305531424126342246915994770675952243756559129 : Int) = (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943 : Int) * 2144315503609 * 9450705435809894201013900514881181776532094676943259592728905071769971689930512729296113961054798844317837030974884274605610405414034904311198005281 := rfl
  have hBridge32 : ((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) = N3.frac (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943) (20265294186049007106432130760976865699941491894741253854300502313583581133297020197336181696485876796699593901136498305531424126342246915994770675952243756559129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2144315503609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-54707751943 : Int) * (-54707751943 : Int) * (4598088979017919292024881 : Int) = (2992938122656820275249 : Int) * 2144315503609 * 2144315503609 := rfl
  have hBridge37 : (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) = N3.frac (2992938122656820275249) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082F01LogY ^ 2) = (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogY) := pow_two q11EdgeS002G000082F01LogY
  have hBridge39 : (q11EdgeS002G000082F01LogY ^ 2) = N3.frac (2992938122656820275249) (4598088979017919292024881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4598088979017919292024881 - (2992938122656820275249 : Int) * 1) * (4598088979017919292024881 : Int) = (4595096040895262471749632 : Int) * 1 * 4598088979017919292024881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2)) = N3.frac (4595096040895262471749632) (4598088979017919292024881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20265294186049007106432130760976865699941491894741253854300502313583581133297020197336181696485876796699593901136498305531424126342246915994770675952243756559129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4598088979017919292024881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20252103320928072412342947616917426280042723693263684657898263135773883931258078195646146802528480429281700875522166242294364896903785476928109087228209647321088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4595096040895262471749632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943 : Int) * 4598088979017919292024881 * (20252103320928072412342947616917426280042723693263684657898263135773883931258078195646146802528480429281700875522166242294364896903785476928109087228209647321088 : Int) = (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943 : Int) * 20265294186049007106432130760976865699941491894741253854300502313583581133297020197336181696485876796699593901136498305531424126342246915994770675952243756559129 * (4595096040895262471749632 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))) = N3.frac (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943) (20252103320928072412342947616917426280042723693263684657898263135773883931258078195646146802528480429281700875522166242294364896903785476928109087228209647321088) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20252103320928072412342947616917426280042723693263684657898263135773883931258078195646146802528480429281700875522166242294364896903785476928109087228209647321088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943 : Int) * (10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544 : Int) = (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943 : Int) * 1 * 20252103320928072412342947616917426280042723693263684657898263135773883931258078195646146802528480429281700875522166242294364896903785476928109087228209647321088 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2)))) = N3.frac (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943) (10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G000082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G000082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G000082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((522401937917 : Int) * 1099511627776 - (1044803875833 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G000082F01LogUp - q11EdgeS002G000082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044803875833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1044803875833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1044803875833 : Int) = (1 : Int) * 1099511627776 * (1044803875833 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082F01LogUp - q11EdgeS002G000082F01LogDown) / q11EdgeS002G000082F01LogDown) = N3.frac (1) (1044803875833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (433169987697628215486224157361844950989802701217028810738379517070719184085242228073542584387414720292969713170890777960185026961553189367628999921270039678812160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-779405049141548375836860935426111160075371648479307842178415525139227401614015588014433587496997079310514447283126179752424052375482989928 : Int) * 10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544 - (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943 : Int) * 15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185) * (433169987697628215486224157361844950989802701217028810738379517070719184085242228073542584387414720292969713170890777960185026961553189367628999921270039678812160 : Int) = (-22107660836815471804552460710301089669685631818153739716633789200244392321838285854475649489518413969472343181826793720111088394749468322413011241237261223915503 : Int) * 15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 * 10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) = N3.frac (-22107660836815471804552460710301089669685631818153739716633789200244392321838285854475649489518413969472343181826793720111088394749468322413011241237261223915503) (433169987697628215486224157361844950989802701217028810738379517070719184085242228073542584387414720292969713170890777960185026961553189367628999921270039678812160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (433169987697628215486224157361844950989802701217028810738379517070719184085242228073542584387414720292969713170890777960185026961553189367628999921270039678812160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (41310309190523931072828689323601241206150312539770966600263549525329512032055113608698137701741668729111644093598439975756170936732596337092304222228054016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-22107660836815471804552460710301089669685631818153739716633789200244392321838285854475649489518413969472343181826793720111088394749468322413011241237261223915503 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 433169987697628215486224157361844950989802701217028810738379517070719184085242228073542584387414720292969713170890777960185026961553189367628999921270039678812160) * (41310309190523931072828689323601241206150312539770966600263549525329512032055113608698137701741668729111644093598439975756170936732596337092304222228054016000000000000000000000 : Int) = (112428146540295915639143754159212925664290204110104342330037930536489569039713228433915216105538644262439504115868582661577151672502458029988159086112766128713874706753975765313 : Int) * 433169987697628215486224157361844950989802701217028810738379517070719184085242228073542584387414720292969713170890777960185026961553189367628999921270039678812160 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) + ((q11EdgeS002G000082F01LogK : Rat) * L2.lo)) = N3.frac (112428146540295915639143754159212925664290204110104342330037930536489569039713228433915216105538644262439504115868582661577151672502458029988159086112766128713874706753975765313) (41310309190523931072828689323601241206150312539770966600263549525329512032055113608698137701741668729111644093598439975756170936732596337092304222228054016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-779405049141548375836860935426111160075371648479307842178415525139227401614015588014433587496997079310514447283126179752424052375482989928 : Int) * 10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544 + (39321972748302368862718115331928718203339417986528206648333671269930400788816845821185647765742519530117464652581474513090572488988291699943 : Int) * 15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185) * (3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440 : Int) = (-198968947531339246210694227376516983002877737557798544433132750952572811777327645812434436798276754442938139856819403442809347770257479526637360354614366406283417 : Int) * 15271397459919871853587938791872942090757754654137256360840696188321578313432258673611235530402092866623475956165895030701277348859680859185 * 10126051660464036206171473808458713140021361846631842328949131567886941965629039097823073401264240214640850437761083121147182448451892738464054543614104823660544 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) = N3.frac (-198968947531339246210694227376516983002877737557798544433132750952572811777327645812434436798276754442938139856819403442809347770257479526637360354614366406283417) (3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044803875833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-198968947531339246210694227376516983002877737557798544433132750952572811777327645812434436798276754442938139856819403442809347770257479526637360354614366406283417 : Int) * 1044803875833 + (1 : Int) * 3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440) * (3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440 : Int) = (-198968947527607895304122945149790805019097099016025379200896018811631797579583970876268356029447735715330377220468670974040645266012521537160216905970284275011737 : Int) * 3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440 * 1044803875833 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) + ((q11EdgeS002G000082F01LogUp - q11EdgeS002G000082F01LogDown) / q11EdgeS002G000082F01LogDown)) = N3.frac (-198968947527607895304122945149790805019097099016025379200896018811631797579583970876268356029447735715330377220468670974040645266012521537160216905970284275011737) (3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (371792782714715379655458203912411170855352812857938699402371945727965608288496022478283239315675018562004796842385959781805538430593367033830738000052486144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-198968947527607895304122945149790805019097099016025379200896018811631797579583970876268356029447735715330377220468670974040645266012521537160216905970284275011737 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440) * (371792782714715379655458203912411170855352812857938699402371945727965608288496022478283239315675018562004796842385959781805538430593367033830738000052486144000000000000000000000 : Int) = (1011853318863019090109178106814633404206072474752282531181336188865193227919417639167543003833828235661738122611619066849006573224450982111347322121139637814890634880351909801143 : Int) * 3898529889278653939376017416256604558908224310953259296645415653636472656767180052661883259486732482636727418538017001641665242653978704308660999291430357109309440 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) + ((q11EdgeS002G000082F01LogUp - q11EdgeS002G000082F01LogDown) / q11EdgeS002G000082F01LogDown)) + ((q11EdgeS002G000082F01LogK : Rat) * L2.hi)) = N3.frac (1011853318863019090109178106814633404206072474752282531181336188865193227919417639167543003833828235661738122611619066849006573224450982111347322121139637814890634880351909801143) (371792782714715379655458203912411170855352812857938699402371945727965608288496022478283239315675018562004796842385959781805538430593367033830738000052486144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41310309190523931072828689323601241206150312539770966600263549525329512032055113608698137701741668729111644093598439975756170936732596337092304222228054016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2992377855131 : Int) * 41310309190523931072828689323601241206150312539770966600263549525329512032055113608698137701741668729111644093598439975756170936732596337092304222228054016000000000000000000000 ≤ (112428146540295915639143754159212925664290204110104342330037930536489569039713228433915216105538644262439504115868582661577151672502458029988159086112766128713874706753975765313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20987287281727447299932826933560793406972795222666236071744649203886805237583983803785687599225895325772612067806139345532759432306653100172592142099556083178554878951988133888 rfl
  have hInt115 : (112428146540295915639143754159212925664290204110104342330037930536489569039713228433915216105538644262439504115868582661577151672502458029988159086112766128713874706753975765313 : Int) * 1099511627776 < ((2992377855131 : Int)+1) * 41310309190523931072828689323601241206150312539770966600263549525329512032055113608698137701741668729111644093598439975756170936732596337092304222228054016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20323021908796483772895862390040447799177517317104730528518900321442706794471129804912450102515773403339032025792300630223411504425943236919712080128497932821445121048011866111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) + ((q11EdgeS002G000082F01LogK : Rat) * L2.lo))) = N3.frac (2992377855131) 1099511627776 := root129_rdn_cert (2992377855131 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (371792782714715379655458203912411170855352812857938699402371945727965608288496022478283239315675018562004796842385959781805538430593367033830738000052486144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2992377855133 : Int)-1) * 371792782714715379655458203912411170855352812857938699402371945727965608288496022478283239315675018562004796842385959781805538430593367033830738000052486144000000000000000000000 < (1011853318863019090109178106814633404206072474752282531181336188865193227919417639167543003833828235661738122611619066849006573224450982111347322121139637814890634880351909801143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208353308451752401165542316705471697749231894232976059125534978259248985393763018788424494701614789021247844798904727282459250408890767783150443038616437705811345165068395347967 rfl
  have hInt119 : (1011853318863019090109178106814633404206072474752282531181336188865193227919417639167543003833828235661738122611619066849006573224450982111347322121139637814890634880351909801143 : Int) * 1099511627776 ≤ (2992377855133 : Int) * 371792782714715379655458203912411170855352812857938699402371945727965608288496022478283239315675018562004796842385959781805538430593367033830738000052486144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163439474262962978489915887206939473106120918624962640276836967468716622894733003689858744614060229540756952043481232499346288021702599250680294961436048438188654834931604652032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) + ((q11EdgeS002G000082F01LogUp - q11EdgeS002G000082F01LogDown) / q11EdgeS002G000082F01LogDown)) + ((q11EdgeS002G000082F01LogK : Rat) * L2.hi))) = N3.frac (2992377855133) 1099511627776 := root129_rup_cert (2992377855133 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082F01LogPositive.lo = N3.frac (2992377855131) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G000082F01LogPositive.hi = N3.frac (2992377855133) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2992377855131 : Int) * 1099511627776 = (2992377855131 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) + ((q11EdgeS002G000082F01LogK : Rat) * L2.lo))) = q11EdgeS002G000082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2992377855133 : Int) * 1099511627776 = (2992377855133 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082F01LogY * q11EdgeS002G000082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F01LogY) * q11EdgeS002G000082F01LogP6) / ((1 : Rat) - (q11EdgeS002G000082F01LogY ^ 2))))) + ((q11EdgeS002G000082F01LogUp - q11EdgeS002G000082F01LogDown) / q11EdgeS002G000082F01LogDown)) + ((q11EdgeS002G000082F01LogK : Rat) * L2.hi))) = q11EdgeS002G000082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082F01LogValue : QI := ⟨((2992377855131 : Rat) / 1099511627776), ((2992377855133 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082F01LogValue_exact : logI q11EdgeS002G000082F01LogArgument = q11EdgeS002G000082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082F01LogArgument q11EdgeS002G000082F01LogK q11EdgeS002G000082F01LogPositive q11EdgeS002G000082F01LogValue q11EdgeS002G000082F01LogK_exact q11EdgeS002G000082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F01LogArgument = N3.frac (93507899534457698461567509049930964970761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (93507899534457698461567509049930964970761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93507899534457698461567509049930964970760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F01LogPositive.lo = N3.frac (2992377855131) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082F01LogPositive.hi = N3.frac (2992377855133) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082F01LogValue.lo = N3.frac (2992377855131) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082F01LogValue.hi = N3.frac (2992377855133) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2992377855131 : Int) * 1099511627776 = (2992377855131 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082F01LogPositive.lo = q11EdgeS002G000082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2992377855133 : Int) * 1099511627776 = (2992377855133 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082F01LogPositive.hi = q11EdgeS002G000082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082F01AtanMagnitude : Rat := ((305590528517455149181 : Rat) / 11060217668750000000)
def q11EdgeS002G000082F01AtanReduced : Rat := ((11060217668750000000 : Rat) / 305590528517455149181)
def q11EdgeS002G000082F01AtanRatio : Rat := ((11060217668750000000 : Rat) / 305590528517455149181)
def q11EdgeS002G000082F01AtanDown : Rat := ((39794551197 : Rat) / 1099511627776)
def q11EdgeS002G000082F01AtanUp : Rat := ((19897275599 : Rat) / 549755813888)
def q11EdgeS002G000082F01AtanIndex : Nat := 0
theorem q11EdgeS002G000082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082F01AtanArgument = q11EdgeS002G000082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082F01AtanArgument = N3.frac (305590528517455149181) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (305590528517455149181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305590528517455149181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082F01AtanMagnitude = N3.frac (305590528517455149181) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305590528517455149181 : Int) * 11060217668750000000 = (305590528517455149181 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082F01AtanArgument = q11EdgeS002G000082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082F01AtanMagnitude = q11EdgeS002G000082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G000082F01AtanMagnitude = N3.frac (305590528517455149181) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (305590528517455149181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294530310848705149180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (305590528517455149181 : Int) = (11060217668750000000 : Int) * 1 * (305590528517455149181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082F01AtanMagnitude) = N3.frac (11060217668750000000) (305590528517455149181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082F01AtanReduced = N3.frac (11060217668750000000) (305590528517455149181) := rfl
  have hInt14 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 305590528517455149181 = (11060217668750000000 : Int) * 305590528517455149181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082F01AtanMagnitude) = q11EdgeS002G000082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082F01AtanIndex_exact : atIdx q11EdgeS002G000082F01AtanReduced = q11EdgeS002G000082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G000082F01AtanReduced = N3.frac (11060217668750000000) (305590528517455149181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305590528517455149181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305590528517455149180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 305590528517455149181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217108787167455149180 rfl
  have hBridge13 : q11EdgeS002G000082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082F01AtanIndex]
theorem q11EdgeS002G000082F01AtanRatio_exact : (q11EdgeS002G000082F01AtanReduced - (q11EdgeS002G000082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082F01AtanReduced * ((q11EdgeS002G000082F01AtanIndex : Rat) / 4)) = q11EdgeS002G000082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G000082F01AtanReduced = N3.frac (11060217668750000000) (305590528517455149181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 305590528517455149181) * (305590528517455149181 : Int) = (11060217668750000000 : Int) * 305590528517455149181 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082F01AtanReduced - ((q11EdgeS002G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (305590528517455149181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305590528517455149181 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082F01AtanReduced * ((q11EdgeS002G000082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082F01AtanReduced * ((q11EdgeS002G000082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (305590528517455149181 : Int) = (11060217668750000000 : Int) * 305590528517455149181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F01AtanReduced - ((q11EdgeS002G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F01AtanReduced * ((q11EdgeS002G000082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (305590528517455149181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082F01AtanRatio = N3.frac (11060217668750000000) (305590528517455149181) := rfl
  have hInt35 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305590528517455149181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 305590528517455149181 = (11060217668750000000 : Int) * 305590528517455149181 := rfl
  have hBridge38 : ((q11EdgeS002G000082F01AtanReduced - ((q11EdgeS002G000082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F01AtanReduced * ((q11EdgeS002G000082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082F01AtanDown_exact : rdn q11EdgeS002G000082F01AtanRatio = q11EdgeS002G000082F01AtanDown := by
  have hBridge1 : q11EdgeS002G000082F01AtanRatio = N3.frac (11060217668750000000) (305590528517455149181) := rfl
  have hInt2 : 0 < (305590528517455149181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39794551197 : Int) * 305590528517455149181 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118031024965422880343 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((39794551197 : Int)+1) * 305590528517455149181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187559503552032268837 rfl
  have hBridge5 : (rdn q11EdgeS002G000082F01AtanRatio) = N3.frac (39794551197) 1099511627776 := root129_rdn_cert (39794551197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39794551197 : Int) * 1099511627776 = (39794551197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082F01AtanRatio) = q11EdgeS002G000082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082F01AtanUp_exact : rup q11EdgeS002G000082F01AtanRatio = q11EdgeS002G000082F01AtanUp := by
  have hBridge1 : q11EdgeS002G000082F01AtanRatio = N3.frac (11060217668750000000) (305590528517455149181) := rfl
  have hInt2 : 0 < (305590528517455149181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39794551198 : Int)-1) * 305590528517455149181 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118031024965422880342 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (39794551198 : Int) * 305590528517455149181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187559503552032268838 rfl
  have hBridge5 : (rup q11EdgeS002G000082F01AtanRatio) = N3.frac (39794551198) 1099511627776 := root129_rup_cert (39794551198 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F01AtanUp = N3.frac (19897275599) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39794551198 : Int) * 549755813888 = (19897275599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082F01AtanRatio) = q11EdgeS002G000082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082F01AtanH0 : Rat := ((993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G000082F01AtanH1 : Rat := ((821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G000082F01AtanH2 : Rat := ((135920059164259277650908260753430585638336107519589225354473346273545511957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G000082F01AtanH3 : Rat := ((16060156274595310236675484855628266541897423732151 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G000082F01AtanH4 : Rat := ((13283931559016185034572655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G000082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F01AtanP1 : Rat := ((1583606304970654132809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G000082F01AtanP2 : Rat := ((2507808929142808424382140701411191810230481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G000082F01AtanP3 : Rat := ((3971382031852255838483644958657211480989464793638654429473951129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G000082F01AtanP4 : Rat := ((6289105625088399524624301764341129043230952871966179791126836666614981899174341491361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G000082F01AtanP5 : Rat := ((9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G000082F01AtanP6 : Rat := ((15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G000082F01AtanH6_exact : hsum (-q11EdgeS002G000082F01AtanDown ^ 2) 6 0 = q11EdgeS002G000082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge8 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (-1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082F01AtanH5_exact : hsum (-q11EdgeS002G000082F01AtanDown ^ 2) 5 1 = q11EdgeS002G000082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge8 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (-1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1583606304970654132809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH6)) = q11EdgeS002G000082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F01AtanDown ^ 2) 5 0 q11EdgeS002G000082F01AtanH6 q11EdgeS002G000082F01AtanH5 q11EdgeS002G000082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f01c16847b32167e : q11EdgeS002G000082F01AtanH4 = N3.frac (13283931559016185034572655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanH4_exact : hsum (-q11EdgeS002G000082F01AtanDown ^ 2) 4 2 = q11EdgeS002G000082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge8 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (-1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F01AtanH4 = N3.frac (13283931559016185034572655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f01c16847b32167e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1583606304970654132809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1583606304970654132809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH5) = N3.frac (-1583606304970654132809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1583606304970654132809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283931559016185034572655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH5)) = N3.frac (13283931559016185034572655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283931559016185034572655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283931559016185034572655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH5)) = q11EdgeS002G000082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F01AtanDown ^ 2) 4 1 q11EdgeS002G000082F01AtanH5 q11EdgeS002G000082F01AtanH4 q11EdgeS002G000082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_afb6e7e3c836150f : q11EdgeS002G000082F01AtanH3 = N3.frac (16060156274595310236675484855628266541897423732151) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanH3_exact : hsum (-q11EdgeS002G000082F01AtanDown ^ 2) 3 3 = q11EdgeS002G000082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge8 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (-1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F01AtanH3 = N3.frac (16060156274595310236675484855628266541897423732151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afb6e7e3c836150f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F01AtanH4 = N3.frac (13283931559016185034572655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f01c16847b32167e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1583606304970654132809 : Int) * (13283931559016185034572655 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-2337390863517409080721186321549524902547748655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH4) = N3.frac (-2337390863517409080721186321549524902547748655) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-2337390863517409080721186321549524902547748655 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16060156274595310236675484855628266541897423732151 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH4)) = N3.frac (16060156274595310236675484855628266541897423732151) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16060156274595310236675484855628266541897423732151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16060156274595310236675484855628266541897423732151 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH4)) = q11EdgeS002G000082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F01AtanDown ^ 2) 3 2 q11EdgeS002G000082F01AtanH4 q11EdgeS002G000082F01AtanH3 q11EdgeS002G000082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_acd93123ef6b3149 : q11EdgeS002G000082F01AtanH2 = N3.frac (135920059164259277650908260753430585638336107519589225354473346273545511957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanH2_exact : hsum (-q11EdgeS002G000082F01AtanDown ^ 2) 2 4 = q11EdgeS002G000082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge8 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (-1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F01AtanH2 = N3.frac (135920059164259277650908260753430585638336107519589225354473346273545511957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_acd93123ef6b3149
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F01AtanH3 = N3.frac (16060156274595310236675484855628266541897423732151) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_afb6e7e3c836150f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1583606304970654132809 : Int) * (16060156274595310236675484855628266541897423732151 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-25432964735263145401129360754828016076030507966686884178066245197242159 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH3) = N3.frac (-25432964735263145401129360754828016076030507966686884178066245197242159) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-25432964735263145401129360754828016076030507966686884178066245197242159 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135920059164259277650908260753430585638336107519589225354473346273545511957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH3)) = N3.frac (135920059164259277650908260753430585638336107519589225354473346273545511957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135920059164259277650908260753430585638336107519589225354473346273545511957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135920059164259277650908260753430585638336107519589225354473346273545511957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH3)) = q11EdgeS002G000082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F01AtanDown ^ 2) 2 3 q11EdgeS002G000082F01AtanH3 q11EdgeS002G000082F01AtanH2 q11EdgeS002G000082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2dfe44f1ab7146ee : q11EdgeS002G000082F01AtanH1 = N3.frac (821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanH1_exact : hsum (-q11EdgeS002G000082F01AtanDown ^ 2) 1 5 = q11EdgeS002G000082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge8 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (-1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F01AtanH1 = N3.frac (821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2dfe44f1ab7146ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F01AtanH2 = N3.frac (135920059164259277650908260753430585638336107519589225354473346273545511957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_acd93123ef6b3149
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1583606304970654132809 : Int) * (135920059164259277650908260753430585638336107519589225354473346273545511957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-215243862664505330737896695489883577516116538013399444911920089275107982722065267534415775497213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH2) = N3.frac (-215243862664505330737896695489883577516116538013399444911920089275107982722065267534415775497213) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-215243862664505330737896695489883577516116538013399444911920089275107982722065267534415775497213 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH2)) = N3.frac (821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH2)) = q11EdgeS002G000082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F01AtanDown ^ 2) 1 4 q11EdgeS002G000082F01AtanH2 q11EdgeS002G000082F01AtanH1 q11EdgeS002G000082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5c1ce7a2745c5cf2 : q11EdgeS002G000082F01AtanH0 = N3.frac (993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanH0_exact : hsum (-q11EdgeS002G000082F01AtanDown ^ 2) 0 6 = q11EdgeS002G000082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge8 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (-1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F01AtanH0 = N3.frac (993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c1ce7a2745c5cf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F01AtanH1 = N3.frac (821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2dfe44f1ab7146ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1583606304970654132809 : Int) * (821709277241556865729869666788807913389492891493271118094875258743729270477380415956237156144090121 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-433754664097536229755438901515740780184723694416629039546947980011102588553408248638777080562938177083836302216532959963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH1) = N3.frac (-433754664097536229755438901515740780184723694416629039546947980011102588553408248638777080562938177083836302216532959963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-433754664097536229755438901515740780184723694416629039546947980011102588553408248638777080562938177083836302216532959963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH1)) = N3.frac (993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F01AtanDown ^ 2)) * q11EdgeS002G000082F01AtanH1)) = q11EdgeS002G000082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F01AtanDown ^ 2) 0 5 q11EdgeS002G000082F01AtanH1 q11EdgeS002G000082F01AtanH0 q11EdgeS002G000082F01AtanH1_exact hBridge33
theorem q11EdgeS002G000082F01AtanP0_exact : (q11EdgeS002G000082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c2a55c01e00e2173 : q11EdgeS002G000082F01AtanP1 = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanP1_exact : (q11EdgeS002G000082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G000082F01AtanP1 = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2a55c01e00e2173
  have hBridge2 : q11EdgeS002G000082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge10 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1583606304970654132809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F01AtanP0 * (q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1583606304970654132809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1583606304970654132809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F01AtanP0 * (q11EdgeS002G000082F01AtanDown ^ 2)) = q11EdgeS002G000082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01AtanDown ^ 2) 0 q11EdgeS002G000082F01AtanP0 q11EdgeS002G000082F01AtanP1 q11EdgeS002G000082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_911913f818cc3847 : q11EdgeS002G000082F01AtanP2 = N3.frac (2507808929142808424382140701411191810230481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanP2_exact : (q11EdgeS002G000082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G000082F01AtanP2 = N3.frac (2507808929142808424382140701411191810230481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_911913f818cc3847
  have hBridge2 : q11EdgeS002G000082F01AtanP1 = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c2a55c01e00e2173
  have hBridge3 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge10 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1583606304970654132809 : Int) * (1583606304970654132809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2507808929142808424382140701411191810230481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F01AtanP1 * (q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (2507808929142808424382140701411191810230481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2507808929142808424382140701411191810230481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2507808929142808424382140701411191810230481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F01AtanP1 * (q11EdgeS002G000082F01AtanDown ^ 2)) = q11EdgeS002G000082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01AtanDown ^ 2) 1 q11EdgeS002G000082F01AtanP1 q11EdgeS002G000082F01AtanP2 q11EdgeS002G000082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f11cd1b0542aa7e : q11EdgeS002G000082F01AtanP3 = N3.frac (3971382031852255838483644958657211480989464793638654429473951129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanP3_exact : (q11EdgeS002G000082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G000082F01AtanP3 = N3.frac (3971382031852255838483644958657211480989464793638654429473951129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f11cd1b0542aa7e
  have hBridge2 : q11EdgeS002G000082F01AtanP2 = N3.frac (2507808929142808424382140701411191810230481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_911913f818cc3847
  have hBridge3 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge10 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2507808929142808424382140701411191810230481 : Int) * (1583606304970654132809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3971382031852255838483644958657211480989464793638654429473951129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F01AtanP2 * (q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (3971382031852255838483644958657211480989464793638654429473951129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3971382031852255838483644958657211480989464793638654429473951129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3971382031852255838483644958657211480989464793638654429473951129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F01AtanP2 * (q11EdgeS002G000082F01AtanDown ^ 2)) = q11EdgeS002G000082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01AtanDown ^ 2) 2 q11EdgeS002G000082F01AtanP2 q11EdgeS002G000082F01AtanP3 q11EdgeS002G000082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d2e2478ea8a5f988 : q11EdgeS002G000082F01AtanP4 = N3.frac (6289105625088399524624301764341129043230952871966179791126836666614981899174341491361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanP4_exact : (q11EdgeS002G000082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G000082F01AtanP4 = N3.frac (6289105625088399524624301764341129043230952871966179791126836666614981899174341491361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2e2478ea8a5f988
  have hBridge2 : q11EdgeS002G000082F01AtanP3 = N3.frac (3971382031852255838483644958657211480989464793638654429473951129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f11cd1b0542aa7e
  have hBridge3 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge10 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3971382031852255838483644958657211480989464793638654429473951129 : Int) * (1583606304970654132809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6289105625088399524624301764341129043230952871966179791126836666614981899174341491361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F01AtanP3 * (q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (6289105625088399524624301764341129043230952871966179791126836666614981899174341491361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6289105625088399524624301764341129043230952871966179791126836666614981899174341491361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6289105625088399524624301764341129043230952871966179791126836666614981899174341491361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F01AtanP3 * (q11EdgeS002G000082F01AtanDown ^ 2)) = q11EdgeS002G000082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01AtanDown ^ 2) 3 q11EdgeS002G000082F01AtanP3 q11EdgeS002G000082F01AtanP4 q11EdgeS002G000082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a5124003d28ad588 : q11EdgeS002G000082F01AtanP5 = N3.frac (9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanP5_exact : (q11EdgeS002G000082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G000082F01AtanP5 = N3.frac (9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5124003d28ad588
  have hBridge2 : q11EdgeS002G000082F01AtanP4 = N3.frac (6289105625088399524624301764341129043230952871966179791126836666614981899174341491361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2e2478ea8a5f988
  have hBridge3 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge10 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6289105625088399524624301764341129043230952871966179791126836666614981899174341491361 : Int) * (1583606304970654132809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F01AtanP4 * (q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F01AtanP4 * (q11EdgeS002G000082F01AtanDown ^ 2)) = q11EdgeS002G000082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01AtanDown ^ 2) 4 q11EdgeS002G000082F01AtanP4 q11EdgeS002G000082F01AtanP5 q11EdgeS002G000082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9eb243c4f69b12af : q11EdgeS002G000082F01AtanP6 = N3.frac (15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanP6_exact : (q11EdgeS002G000082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G000082F01AtanP6 = N3.frac (15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9eb243c4f69b12af
  have hBridge2 : q11EdgeS002G000082F01AtanP5 = N3.frac (9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a5124003d28ad588
  have hBridge3 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39794551197 : Int) * (39794551197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1583606304970654132809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F01AtanDown ^ 2) = (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanDown) := pow_two q11EdgeS002G000082F01AtanDown
  have hBridge10 : (q11EdgeS002G000082F01AtanDown ^ 2) = N3.frac (1583606304970654132809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9959467320516396411130031820148863829931692786681851623470942060762632073938929077598343453144639220163049 : Int) * (1583606304970654132809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F01AtanP5 * (q11EdgeS002G000082F01AtanDown ^ 2)) = N3.frac (15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F01AtanP5 * (q11EdgeS002G000082F01AtanDown ^ 2)) = q11EdgeS002G000082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F01AtanDown ^ 2) 5 q11EdgeS002G000082F01AtanP5 q11EdgeS002G000082F01AtanP6 q11EdgeS002G000082F01AtanP5_exact hBridge19
def q11EdgeS002G000082F01AtanSeries : QI := ⟨((621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Rat) / (5005 * 2 ^ 520)), ((621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G000082F01AtanShifted : QI := ⟨((621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Rat) / (5005 * 2 ^ 520)), ((621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G000082F01AtanPositive : QI := ⟨((502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423 : Rat) / (95462799072265625 * 2 ^ 520)), ((502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G000082F01AtanValue : QI := ⟨((1687331637341 : Rat) / 1099511627776), ((1687331637343 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d7805cbfa5a9afca : q11EdgeS002G000082F01AtanSeries.lo = N3.frac (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1b30fd38cfbfd74 : q11EdgeS002G000082F01AtanSeries.hi = N3.frac (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanSeries_exact : atser q11EdgeS002G000082F01AtanRatio = q11EdgeS002G000082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082F01AtanRatio q11EdgeS002G000082F01AtanDown q11EdgeS002G000082F01AtanUp q11EdgeS002G000082F01AtanH0 q11EdgeS002G000082F01AtanP6 q11EdgeS002G000082F01AtanSeries
    q11EdgeS002G000082F01AtanDown_exact q11EdgeS002G000082F01AtanUp_exact q11EdgeS002G000082F01AtanH0_exact q11EdgeS002G000082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F01AtanDown = N3.frac (39794551197) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082F01AtanUp = N3.frac (19897275599) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082F01AtanH0 = N3.frac (993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c1ce7a2745c5cf2
  have hBridge7 : q11EdgeS002G000082F01AtanP6 = N3.frac (15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9eb243c4f69b12af
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39794551197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39794551197 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (39794551197 : Int) * (993732448399362270787773442319643830836752006544834423400256904288138231887930451683774683932290126925738884907291251989797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (39545136793948582587014227772025992865038335073640892537889498200647045708677306325905306513956012737403944272496892325898204838137009 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanH0) = N3.frac (39545136793948582587014227772025992865038335073640892537889498200647045708677306325905306513956012737403944272496892325898204838137009) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39794551197 : Int) * (15771875242918952007263911766619435851640583860509681192883291520401051256522118219215162244999353625782900610555430354680374641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (627634696827035047374649652687227855613368510880024414744342176454475604200290613637444243117288235093125217553910631855696037222414995277 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanP6) = N3.frac (627634696827035047374649652687227855613368510880024414744342176454475604200290613637444243117288235093125217553910631855696037222414995277) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (627634696827035047374649652687227855613368510880024414744342176454475604200290613637444243117288235093125217553910631855696037222414995277 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (627634696827035047374649652687227855613368510880024414744342176454475604200290613637444243117288235093125217553910631855696037222414995277 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanP6) / (13 : Rat)) = N3.frac (627634696827035047374649652687227855613368510880024414744342176454475604200290613637444243117288235093125217553910631855696037222414995277) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((39545136793948582587014227772025992865038335073640892537889498200647045708677306325905306513956012737403944272496892325898204838137009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (627634696827035047374649652687227855613368510880024414744342176454475604200290613637444243117288235093125217553910631855696037222414995277 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanH0) - ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanP6) / (13 : Rat))) = N3.frac (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((39545136793948582587014227772025992865038335073640892537889498200647045708677306325905306513956012737403944272496892325898204838137009 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (627634696827035047374649652687227855613368510880024414744342176454475604200290613637444243117288235093125217553910631855696037222414995277 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (621492779835159950351275317688646425100312473283439589340924277965060548344655506633300676746997650041039893106123675505535064067035424255848572454228257260237 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanH0) + ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanP6) / (13 : Rat))) = N3.frac (621492779835159950351275317688646425100312473283439589340924277965060548344655506633300676746997650041039893106123675505535064067035424255848572454228257260237) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19897275599 : Int) * 1099511627776 - (39794551197 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G000082F01AtanUp - q11EdgeS002G000082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((621492779835159950351275317688646425100312473283439589340924277965060548344655506633300676746997650041039893106123675505535064067035424255848572454228257260237 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanH0) + ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F01AtanUp - q11EdgeS002G000082F01AtanDown)) = N3.frac (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082F01AtanSeries.lo = N3.frac (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7805cbfa5a9afca
  have hBridge52 : q11EdgeS002G000082F01AtanSeries.hi = N3.frac (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1b30fd38cfbfd74
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanH0) - ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanP6) / (13 : Rat))) = q11EdgeS002G000082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanH0) + ((q11EdgeS002G000082F01AtanDown * q11EdgeS002G000082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F01AtanUp - q11EdgeS002G000082F01AtanDown)) = q11EdgeS002G000082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5095861f7a21ccf3 : q11EdgeS002G000082F01AtanShifted.lo = N3.frac (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff7c91b7743067be : q11EdgeS002G000082F01AtanShifted.hi = N3.frac (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanShifted_exact : atanS q11EdgeS002G000082F01AtanReduced = q11EdgeS002G000082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082F01AtanReduced q11EdgeS002G000082F01AtanRatio q11EdgeS002G000082F01AtanIndex q11EdgeS002G000082F01AtanSeries q11EdgeS002G000082F01AtanShifted
    q11EdgeS002G000082F01AtanIndex_exact q11EdgeS002G000082F01AtanRatio_exact q11EdgeS002G000082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F01AtanSeries.lo = N3.frac (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7805cbfa5a9afca
  have hBridge5 : q11EdgeS002G000082F01AtanSeries.hi = N3.frac (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1b30fd38cfbfd74
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082F01AtanSeries.lo) = N3.frac (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082F01AtanSeries.hi) = N3.frac (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082F01AtanShifted.lo = N3.frac (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5095861f7a21ccf3
  have hBridge17 : q11EdgeS002G000082F01AtanShifted.hi = N3.frac (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7c91b7743067be
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082F01AtanSeries.lo) = q11EdgeS002G000082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082F01AtanSeries.hi) = q11EdgeS002G000082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a726d79ea3dadccc : q11EdgeS002G000082F01AtanPositive.lo = N3.frac (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03c2a9baf10d7bdc : q11EdgeS002G000082F01AtanPositive.hi = N3.frac (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F01AtanPositive_exact : atanP q11EdgeS002G000082F01AtanMagnitude = q11EdgeS002G000082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082F01AtanMagnitude q11EdgeS002G000082F01AtanReduced q11EdgeS002G000082F01AtanShifted q11EdgeS002G000082F01AtanPositive
    q11EdgeS002G000082F01AtanReduced_exact q11EdgeS002G000082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F01AtanMagnitude = N3.frac (305590528517455149181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (305590528517455149181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294530310848705149180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082F01AtanShifted.lo = N3.frac (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5095861f7a21ccf3
  have hBridge24 : q11EdgeS002G000082F01AtanShifted.hi = N3.frac (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff7c91b7743067be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (621492779850784301845606858806711319235427270643711323044962458575110628927580492186093603675699782086872670421778609295797704214627141374123410322186239591117 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F01AtanShifted.hi) = N3.frac (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (621492779835159949867996601131829438621832240714274140518630524587441748991512030763354461512773877540207825905811734483828646550524237726962623792968710896947 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F01AtanShifted.lo) = N3.frac (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082F01AtanPositive.lo = N3.frac (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a726d79ea3dadccc
  have hBridge46 : q11EdgeS002G000082F01AtanPositive.hi = N3.frac (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03c2a9baf10d7bdc
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F01AtanShifted.hi) = q11EdgeS002G000082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F01AtanShifted.lo) = q11EdgeS002G000082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082F01AtanValue_exact : atanI q11EdgeS002G000082F01AtanArgument = q11EdgeS002G000082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082F01AtanArgument q11EdgeS002G000082F01AtanMagnitude q11EdgeS002G000082F01AtanPositive q11EdgeS002G000082F01AtanValue
    q11EdgeS002G000082F01AtanMagnitude_exact q11EdgeS002G000082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F01AtanArgument = N3.frac (305590528517455149181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (305590528517455149181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305590528517455149181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F01AtanPositive.lo = N3.frac (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a726d79ea3dadccc
  have hBridge10 : q11EdgeS002G000082F01AtanPositive.hi = N3.frac (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03c2a9baf10d7bdc
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1687331637341 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 161311478802980704347934796682274630870142544708816409064369593859308426230582266662612825556600970001273173606488015213773944749561015865932925419803539448901416527748661248 rfl
  have hInt13 : (502843143259609819140588747215409763443445680379277200309398927227771899732622682298410995205926413548666810695180343160800564575973926426291744984865835572098489193239312423 : Int) * 1099511627776 < ((1687331637341 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 166354921047423096840385491970168044266743324100094376362907872087114566789525656281202510685222036129530583474680747894248702630682111978705260191892998151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G000082F01AtanPositive.lo) = N3.frac (1687331637341) 1099511627776 := root129_rdn_cert (1687331637341 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1687331637343 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 161311490739435057528649196632792016276514274285953030066257216763286424580456485672305098308994574649956950184852916907300389671155855663130644763946049727319828135344603135 rfl
  have hInt17 : (502843143259907830006057841270533400350494975111903983969475368862535846053559203551153729185059811145004098064331331261446058612846576723139093682605703415724031500692326361 : Int) * 1099511627776 ≤ (1687331637343 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 166354909110968743659671092019650658860371594522957755361020249183136568439651437271510237932828431480846806896315846200722257709087272181507540847750487872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G000082F01AtanPositive.hi) = N3.frac (1687331637343) 1099511627776 := root129_rup_cert (1687331637343 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082F01AtanValue.lo = N3.frac (1687331637341) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082F01AtanValue.hi = N3.frac (1687331637343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687331637341 : Int) * 1099511627776 = (1687331637341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082F01AtanPositive.lo) = q11EdgeS002G000082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687331637343 : Int) * 1099511627776 = (1687331637343 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082F01AtanPositive.hi) = q11EdgeS002G000082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082F01 : EV := ⟨⟨((55740200351 : Rat) / 34359738368), ((1783686411237 : Rat) / 1099511627776)⟩, ⟨((2992377855131 : Rat) / 2199023255552), ((2992377855133 : Rat) / 2199023255552)⟩, ⟨((1687331637341 : Rat) / 1099511627776), ((1687331637343 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G000082F01AtU_exact : edge q11EdgeS002G000082F01U q11EdgeS002G000082Y = q11EdgeS002G000082F01 := by
  refine q11Edge082_exact q11EdgeS002G000082F01U q11EdgeS002G000082Y q11EdgeS002G000082F01LogArgument q11EdgeS002G000082F01AtanArgument q11EdgeS002G000082F01LogValue q11EdgeS002G000082F01AtanValue q11EdgeS002G000082F01
    q11EdgeS002G000082F01LogArgument_exact q11EdgeS002G000082F01AtanArgument_exact q11EdgeS002G000082F01LogValue_exact q11EdgeS002G000082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F01U = N3.frac (305590528517455149181) (78423583877207845000) := rfl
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
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (305590528517455149181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305590528517455149181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082F01LogValue.lo = N3.frac (2992377855131) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082F01LogValue.hi = N3.frac (2992377855133) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2992377855131 : Int) * (2199023255552 : Int) = (2992377855131 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.lo) = N3.frac (2992377855131) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2992377855133 : Int) * (2199023255552 : Int) = (2992377855133 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.hi) = N3.frac (2992377855133) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082F01AtanValue.lo = N3.frac (1687331637341) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082F01AtanValue.hi = N3.frac (1687331637343) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2992377855131 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793354599579 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.lo) - (1 : Rat)) = N3.frac (793354599579) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305590528517455149181 : Int) * (793354599579 : Int) * (172455284729712933923654205440000 : Int) = (242441651387100610390583964794799 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.lo) - (1 : Rat))) = N3.frac (242441651387100610390583964794799) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1687331637341 : Int) * (1077845529560705837022838784 : Int) = (233278189854497443359921875 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082F01AtanValue.lo) = N3.frac (233278189854497443359921875) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((242441651387100610390583964794799 : Int) * 1077845529560705837022838784 + (233278189854497443359921875 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (279766161763820201328171464794799 : Int) * 172455284729712933923654205440000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F01AtanValue.lo)) = N3.frac (279766161763820201328171464794799) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2992377855133 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (793354599581 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.hi) - (1 : Rat)) = N3.frac (793354599581) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305590528517455149181 : Int) * (793354599581 : Int) * (172455284729712933923654205440000 : Int) = (242441651387711791447618875093161 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.hi) - (1 : Rat))) = N3.frac (242441651387711791447618875093161) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (1687331637343 : Int) * (1077845529560705837022838784 : Int) = (233278189854773948801640625 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082F01AtanValue.hi) = N3.frac (233278189854773948801640625) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((242441651387711791447618875093161 : Int) * 1077845529560705837022838784 + (233278189854773948801640625 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (279766161764475623255881375093161 : Int) * 172455284729712933923654205440000 * 1077845529560705837022838784 := rfl
  have hBridge77 : ((q11EdgeS002G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F01AtanValue.hi)) = N3.frac (279766161764475623255881375093161) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1783686411232 : Int) * 172455284729712933923654205440000 ≤ (279766161763820201328171464794799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47286598673526045545674806657024 rfl
  have hInt80 : (279766161763820201328171464794799 : Int) * 1099511627776 < ((1783686411232 : Int)+1) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125168686056186888377979398782975 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F01AtanValue.lo))) = N3.frac (1783686411232) 1099511627776 := root129_rdn_cert (1783686411232 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1783686411237 : Int)-1) * 172455284729712933923654205440000 < (279766161764475623255881375093161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78109490371081581930006431399935 rfl
  have hInt84 : (279766161764475623255881375093161 : Int) * 1099511627776 ≤ (1783686411237 : Int) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94345794358631351993647774040064 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F01AtanValue.hi))) = N3.frac (1783686411237) 1099511627776 := root129_rup_cert (1783686411237 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082F01.g.lo = N3.frac (55740200351) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1783686411232 : Int) * 34359738368 = (55740200351 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F01AtanValue.lo))) = q11EdgeS002G000082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082F01.g.hi = N3.frac (1783686411237) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1783686411237 : Int) * 1099511627776 = (1783686411237 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F01AtanValue.hi))) = q11EdgeS002G000082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082F01.l.lo = N3.frac (2992377855131) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2992377855131 : Int) * 2199023255552 = (2992377855131 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.lo) = q11EdgeS002G000082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082F01.l.hi = N3.frac (2992377855133) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2992377855133 : Int) * 2199023255552 = (2992377855133 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F01LogValue.hi) = q11EdgeS002G000082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082F01.a.lo = N3.frac (1687331637341) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687331637341 : Int) * 1099511627776 = (1687331637341 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082F01AtanValue.lo = q11EdgeS002G000082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082F01.a.hi = N3.frac (1687331637343) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687331637343 : Int) * 1099511627776 = (1687331637343 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G000082F01AtanValue.hi = q11EdgeS002G000082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082F01_exact : edge (q11EdgeS002G000082X + frequencyEdge 1) q11EdgeS002G000082Y = q11EdgeS002G000082F01 := by
  rw [q11EdgeS002G000082F01U_exact]
  exact q11EdgeS002G000082F01AtU_exact

end Li2Lean.P0.Q11Data
end
