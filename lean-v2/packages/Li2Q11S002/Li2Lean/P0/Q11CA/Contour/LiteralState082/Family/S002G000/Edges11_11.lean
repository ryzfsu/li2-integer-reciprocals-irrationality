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
def q11EdgeS002G000082F02U : Rat := ((384014112394662994181 : Rat) / 78423583877207845000)
def q11EdgeS002G000082F02LogArgument : Rat := ((147589166933140992339841206019912039860761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082F02AtanArgument : Rat := ((384014112394662994181 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082F02U_exact : q11EdgeS002G000082X + frequencyEdge 2 = q11EdgeS002G000082F02U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 2 + (5 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (384014112394662994181 : Int) * 78423583877207845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G000082X + frequencyEdge 2) = N3.frac (384014112394662994181) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082F02U = N3.frac (384014112394662994181) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384014112394662994181 : Int) * 78423583877207845000 = (384014112394662994181 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X + frequencyEdge 2) = q11EdgeS002G000082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082F02LogArgument_exact : q11EdgeS002G000082F02U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082F02LogArgument := by
  have hBridge1 : q11EdgeS002G000082F02U = N3.frac (384014112394662994181) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384014112394662994181 : Int) * (384014112394662994181 : Int) * (6150258508145454250710873329544025000000 : Int) = (147466838518260862655114643519912039860761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082F02U * q11EdgeS002G000082F02U) = N3.frac (147466838518260862655114643519912039860761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02U ^ 2) = (q11EdgeS002G000082F02U * q11EdgeS002G000082F02U) := pow_two q11EdgeS002G000082F02U
  have hBridge8 : (q11EdgeS002G000082F02U ^ 2) = N3.frac (147466838518260862655114643519912039860761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((147466838518260862655114643519912039860761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (147589166933140992339841206019912039860761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082F02U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (147589166933140992339841206019912039860761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082F02LogArgument = N3.frac (147589166933140992339841206019912039860761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147589166933140992339841206019912039860761 : Int) * 6150258508145454250710873329544025000000 = (147589166933140992339841206019912039860761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082F02U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082F02AtanArgument_exact : q11EdgeS002G000082F02U / q11EdgeS002G000082Y = q11EdgeS002G000082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G000082F02U = N3.frac (384014112394662994181) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (384014112394662994181 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (384014112394662994181 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082F02U / q11EdgeS002G000082Y) = N3.frac (384014112394662994181) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082F02AtanArgument = N3.frac (384014112394662994181) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384014112394662994181 : Int) * 11060217668750000000 = (384014112394662994181 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082F02U / q11EdgeS002G000082Y) = q11EdgeS002G000082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082F02LogK : Int := 5
def q11EdgeS002G000082F02LogDown : Rat := ((824538538511 : Rat) / 1099511627776)
def q11EdgeS002G000082F02LogUp : Rat := ((51533658657 : Rat) / 68719476736)
def q11EdgeS002G000082F02LogY : Rat := ((-274973089265 : Rat) / 1924050166287)
theorem q11EdgeS002G000082F02LogK_exact : logRed q11EdgeS002G000082F02LogArgument = q11EdgeS002G000082F02LogK := by
  have hBridge1 : q11EdgeS002G000082F02LogArgument = N3.frac (147589166933140992339841206019912039860761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (445533839943921246642427979481066100841 : Int) * 147589166933140992339841206019912039860761 + (-10691577954123221649084707778402504212433 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082F02LogArgument.num = (147589166933140992339841206019912039860761 : Int) ∧ q11EdgeS002G000082F02LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (445533839943921246642427979481066100841) (-10691577954123221649084707778402504212433) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147589166933140992339841206019912039860761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147589166933140992339841206019912039860761 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147589166933140992339841206019912039860761 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (147589166933140992339841206019912039860761 : Int) * 1 * (98404136130327268011373973272704400000000 : Int) = (147589166933140992339841206019912039860761 : Int) * 6150258508145454250710873329544025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082F02LogArgument / pow2z (4 : Int)) = N3.frac (147589166933140992339841206019912039860761) (98404136130327268011373973272704400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (98404136130327268011373973272704400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98404136130327268011373973272704399999999 rfl
  have hInt41 : (4 : Int) * 98404136130327268011373973272704400000000 < (147589166933140992339841206019912039860761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49150956278113904974027724968918519582282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G000082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G000082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147589166933140992339841206019912039860761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G000082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G000082F02LogDown_exact : rdn (q11EdgeS002G000082F02LogArgument / pow2z q11EdgeS002G000082F02LogK) = q11EdgeS002G000082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogArgument = N3.frac (147589166933140992339841206019912039860761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196808272260654536022747946545408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147589166933140992339841206019912039860761 : Int) * 1 * (196808272260654536022747946545408800000000 : Int) = (147589166933140992339841206019912039860761 : Int) * 6150258508145454250710873329544025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F02LogArgument / pow2z q11EdgeS002G000082F02LogK) = N3.frac (147589166933140992339841206019912039860761) (196808272260654536022747946545408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196808272260654536022747946545408800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824538538511 : Int) * 196808272260654536022747946545408800000000 ≤ (147589166933140992339841206019912039860761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86573067631356913634733966607626700097536 rfl
  have hInt18 : (147589166933140992339841206019912039860761 : Int) * 1099511627776 < ((824538538511 : Int)+1) * 196808272260654536022747946545408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110235204629297622388013979937782099902463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082F02LogArgument / pow2z q11EdgeS002G000082F02LogK)) = N3.frac (824538538511) 1099511627776 := root129_rdn_cert (824538538511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F02LogDown = N3.frac (824538538511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824538538511 : Int) * 1099511627776 = (824538538511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082F02LogArgument / pow2z q11EdgeS002G000082F02LogK)) = q11EdgeS002G000082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F02LogUp_exact : rup (q11EdgeS002G000082F02LogArgument / pow2z q11EdgeS002G000082F02LogK) = q11EdgeS002G000082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G000082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogArgument = N3.frac (147589166933140992339841206019912039860761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196808272260654536022747946545408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147589166933140992339841206019912039860761 : Int) * 1 * (196808272260654536022747946545408800000000 : Int) = (147589166933140992339841206019912039860761 : Int) * 6150258508145454250710873329544025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F02LogArgument / pow2z q11EdgeS002G000082F02LogK) = N3.frac (147589166933140992339841206019912039860761) (196808272260654536022747946545408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196808272260654536022747946545408800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824538538512 : Int)-1) * 196808272260654536022747946545408800000000 < (147589166933140992339841206019912039860761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86573067631356913634733966607626700097535 rfl
  have hInt18 : (147589166933140992339841206019912039860761 : Int) * 1099511627776 ≤ (824538538512 : Int) * 196808272260654536022747946545408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110235204629297622388013979937782099902464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082F02LogArgument / pow2z q11EdgeS002G000082F02LogK)) = N3.frac (824538538512) 1099511627776 := root129_rup_cert (824538538512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F02LogUp = N3.frac (51533658657) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824538538512 : Int) * 68719476736 = (51533658657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082F02LogArgument / pow2z q11EdgeS002G000082F02LogK)) = q11EdgeS002G000082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F02LogY_exact : logCoordinate q11EdgeS002G000082F02LogDown = q11EdgeS002G000082F02LogY := by
  have hBridge1 : q11EdgeS002G000082F02LogDown = N3.frac (824538538511) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((824538538511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-274973089265 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082F02LogDown - (1 : Rat)) = N3.frac (-274973089265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((824538538511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1924050166287 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082F02LogDown + (1 : Rat)) = N3.frac (1924050166287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-274973089265 : Int) * 1099511627776 * (1924050166287 : Int) = (-274973089265 : Int) * 1099511627776 * (1924050166287 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082F02LogDown - (1 : Rat)) / (q11EdgeS002G000082F02LogDown + (1 : Rat))) = N3.frac (-274973089265) (1924050166287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082F02LogDown = ((q11EdgeS002G000082F02LogDown - (1 : Rat)) / (q11EdgeS002G000082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082F02LogDown = N3.frac (-274973089265) (1924050166287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt23 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274973089265 : Int) * 1924050166287 = (-274973089265 : Int) * 1924050166287 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082F02LogDown = q11EdgeS002G000082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082F02LogH0 : Rat := ((2566956847196091223645848377868778464633311248989371000552478396761220651635914571175623784944554314119683696927511028201388 : Rat) / 2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113)
def q11EdgeS002G000082F02LogH1 : Rat := ((232406888778968154864307735005255618976278628005819642367213274613072716281555106757729191938804819 : Rat) / 688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377)
def q11EdgeS002G000082F02LogH2 : Rat := ((188782046359115124652862633961263017088959364239015414036458845044869994208 : Rat) / 930121712935649827289705277375476058926521247251749506119437823026967059165)
def q11EdgeS002G000082F02LogH3 : Rat := ((51061699214834929781255065937790685523093175660157 : Rat) / 351750752964040409629415792855203811023825782266799)
def q11EdgeS002G000082F02LogH4 : Rat := ((1533413009802177584784892 : Rat) / 13573886488759785288343353)
def q11EdgeS002G000082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F02LogP1 : Rat := ((75610199819937658240225 : Rat) / 3701969042389032351366369)
def q11EdgeS002G000082F02LogP2 : Rat := ((5716902316810900686572567510014011843808050625 : Rat) / 13704574790806769206340875046306641987941264244161)
def q11EdgeS002G000082F02LogP3 : Rat := ((432256126525136744315035254247895596938359074047675201186725211390625 : Rat) / 50733911614671808761256651493207785032355704395549973061060244892380021409)
def q11EdgeS002G000082F02LogP4 : Rat := ((32682972099957843882882962523614776374266531456051286761310022760387288706640049562562890625 : Rat) / 187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921)
def q11EdgeS002G000082F02LogP5 : Rat := ((2471166051187260075565756874893111067478820029176988470594915835592277652493855661501570827055831297939326650390625 : Rat) / 695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849)
def q11EdgeS002G000082F02LogP6 : Rat := ((186845358918515025711507925339035500191216444964919169994358370299022608459622110720115178598261212089116979566997377350123592246337890625 : Rat) / 2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281)
theorem q11EdgeS002G000082F02LogH6_exact : hsum (q11EdgeS002G000082F02LogY ^ 2) 6 0 = q11EdgeS002G000082F02LogH6 := by
  have hBridge1 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt2 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge6 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge8 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082F02LogH5_exact : hsum (q11EdgeS002G000082F02LogY ^ 2) 5 1 = q11EdgeS002G000082F02LogH5 := by
  have hBridge1 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt2 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge6 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge8 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75610199819937658240225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3701969042389032351366369 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH6)) = q11EdgeS002G000082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 5 0 q11EdgeS002G000082F02LogH6 q11EdgeS002G000082F02LogH5 q11EdgeS002G000082F02LogH6_exact hBridge32
theorem q11EdgeS002G000082F02LogH4_exact : hsum (q11EdgeS002G000082F02LogY ^ 2) 4 2 = q11EdgeS002G000082F02LogH4 := by
  have hBridge1 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt2 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge6 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge8 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogH4 = N3.frac (1533413009802177584784892) (13573886488759785288343353) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40721659466279355865030059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75610199819937658240225 : Int) * (1 : Int) * (40721659466279355865030059 : Int) = (75610199819937658240225 : Int) * 3701969042389032351366369 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH5) = N3.frac (75610199819937658240225) (40721659466279355865030059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40721659466279355865030059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13573886488759785288343353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40721659466279355865030059 + (75610199819937658240225 : Int) * 9) * (13573886488759785288343353 : Int) = (1533413009802177584784892 : Int) * 9 * 40721659466279355865030059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH5)) = N3.frac (1533413009802177584784892) (13573886488759785288343353) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13573886488759785288343353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13573886488759785288343353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1533413009802177584784892 : Int) * 13573886488759785288343353 = (1533413009802177584784892 : Int) * 13573886488759785288343353 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH5)) = q11EdgeS002G000082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 4 1 q11EdgeS002G000082F02LogH5 q11EdgeS002G000082F02LogH4 q11EdgeS002G000082F02LogH5_exact hBridge32
theorem q11EdgeS002G000082F02LogH3_exact : hsum (q11EdgeS002G000082F02LogY ^ 2) 3 3 = q11EdgeS002G000082F02LogH3 := by
  have hBridge1 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt2 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge6 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge8 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogH3 = N3.frac (51061699214834929781255065937790685523093175660157) (351750752964040409629415792855203811023825782266799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F02LogH4 = N3.frac (1533413009802177584784892) (13573886488759785288343353) := rfl
  have hInt19 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13573886488759785288343353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50250107566291487089916541836457687289117968895257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75610199819937658240225 : Int) * (1533413009802177584784892 : Int) * (50250107566291487089916541836457687289117968895257 : Int) = (115941664077634670191217728761856890567886680700 : Int) * 3701969042389032351366369 * 13573886488759785288343353 := rfl
  have hBridge23 : ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH4) = N3.frac (115941664077634670191217728761856890567886680700) (50250107566291487089916541836457687289117968895257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50250107566291487089916541836457687289117968895257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351750752964040409629415792855203811023825782266799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50250107566291487089916541836457687289117968895257 + (115941664077634670191217728761856890567886680700 : Int) * 7) * (351750752964040409629415792855203811023825782266799 : Int) = (51061699214834929781255065937790685523093175660157 : Int) * 7 * 50250107566291487089916541836457687289117968895257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH4)) = N3.frac (51061699214834929781255065937790685523093175660157) (351750752964040409629415792855203811023825782266799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351750752964040409629415792855203811023825782266799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351750752964040409629415792855203811023825782266799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51061699214834929781255065937790685523093175660157 : Int) * 351750752964040409629415792855203811023825782266799 = (51061699214834929781255065937790685523093175660157 : Int) * 351750752964040409629415792855203811023825782266799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH4)) = q11EdgeS002G000082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 3 2 q11EdgeS002G000082F02LogH4 q11EdgeS002G000082F02LogH3 q11EdgeS002G000082F02LogH4_exact hBridge32
theorem q11EdgeS002G000082F02LogH2_exact : hsum (q11EdgeS002G000082F02LogY ^ 2) 2 4 = q11EdgeS002G000082F02LogH2 := by
  have hBridge1 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt2 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge6 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge8 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogH2 = N3.frac (188782046359115124652862633961263017088959364239015414036458845044869994208) (930121712935649827289705277375476058926521247251749506119437823026967059165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F02LogH3 = N3.frac (51061699214834929781255065937790685523093175660157) (351750752964040409629415792855203811023825782266799) := rfl
  have hInt19 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351750752964040409629415792855203811023825782266799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186024342587129965457941055475095211785304249450349901223887564605393411833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75610199819937658240225 : Int) * (51061699214834929781255065937790685523093175660157 : Int) * (186024342587129965457941055475095211785304249450349901223887564605393411833 : Int) = (551540754397031838984315697233561060731022957733102562514256087895316475 : Int) * 3701969042389032351366369 * 351750752964040409629415792855203811023825782266799 := rfl
  have hBridge23 : ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH3) = N3.frac (551540754397031838984315697233561060731022957733102562514256087895316475) (186024342587129965457941055475095211785304249450349901223887564605393411833) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186024342587129965457941055475095211785304249450349901223887564605393411833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (930121712935649827289705277375476058926521247251749506119437823026967059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186024342587129965457941055475095211785304249450349901223887564605393411833 + (551540754397031838984315697233561060731022957733102562514256087895316475 : Int) * 5) * (930121712935649827289705277375476058926521247251749506119437823026967059165 : Int) = (188782046359115124652862633961263017088959364239015414036458845044869994208 : Int) * 5 * 186024342587129965457941055475095211785304249450349901223887564605393411833 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH3)) = N3.frac (188782046359115124652862633961263017088959364239015414036458845044869994208) (930121712935649827289705277375476058926521247251749506119437823026967059165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (930121712935649827289705277375476058926521247251749506119437823026967059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (930121712935649827289705277375476058926521247251749506119437823026967059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188782046359115124652862633961263017088959364239015414036458845044869994208 : Int) * 930121712935649827289705277375476058926521247251749506119437823026967059165 = (188782046359115124652862633961263017088959364239015414036458845044869994208 : Int) * 930121712935649827289705277375476058926521247251749506119437823026967059165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH3)) = q11EdgeS002G000082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 2 3 q11EdgeS002G000082F02LogH3 q11EdgeS002G000082F02LogH2 q11EdgeS002G000082F02LogH3_exact hBridge32
theorem q11EdgeS002G000082F02LogH1_exact : hsum (q11EdgeS002G000082F02LogY ^ 2) 1 5 = q11EdgeS002G000082F02LogH1 := by
  have hBridge1 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt2 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge6 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge8 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogH1 = N3.frac (232406888778968154864307735005255618976278628005819642367213274613072716281555106757729191938804819) (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F02LogH2 = N3.frac (188782046359115124652862633961263017088959364239015414036458845044869994208) (930121712935649827289705277375476058926521247251749506119437823026967059165) := rfl
  have hInt19 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (930121712935649827289705277375476058926521247251749506119437823026967059165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75610199819937658240225 : Int) * (188782046359115124652862633961263017088959364239015414036458845044869994208 : Int) * (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 : Int) = (2854769649525885809680639804067987383815961086061033214173312122884930809515932281656995844523360 : Int) * 3701969042389032351366369 * 930121712935649827289705277375476058926521247251749506119437823026967059165 := rfl
  have hBridge23 : ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH2) = N3.frac (2854769649525885809680639804067987383815961086061033214173312122884930809515932281656995844523360) (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 + (2854769649525885809680639804067987383815961086061033214173312122884930809515932281656995844523360 : Int) * 3) * (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 : Int) = (232406888778968154864307735005255618976278628005819642367213274613072716281555106757729191938804819 : Int) * 3 * 688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH2)) = N3.frac (232406888778968154864307735005255618976278628005819642367213274613072716281555106757729191938804819) (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232406888778968154864307735005255618976278628005819642367213274613072716281555106757729191938804819 : Int) * 688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 = (232406888778968154864307735005255618976278628005819642367213274613072716281555106757729191938804819 : Int) * 688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH2)) = q11EdgeS002G000082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 1 4 q11EdgeS002G000082F02LogH2 q11EdgeS002G000082F02LogH1 q11EdgeS002G000082F02LogH2_exact hBridge32
theorem q11EdgeS002G000082F02LogH0_exact : hsum (q11EdgeS002G000082F02LogY ^ 2) 0 6 = q11EdgeS002G000082F02LogH0 := by
  have hBridge1 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt2 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge6 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge8 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F02LogH0 = N3.frac (2566956847196091223645848377868778464633311248989371000552478396761220651635914571175623784944554314119683696927511028201388) (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F02LogH1 = N3.frac (232406888778968154864307735005255618976278628005819642367213274613072716281555106757729191938804819) (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377) := rfl
  have hInt19 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75610199819937658240225 : Int) * (232406888778968154864307735005255618976278628005819642367213274613072716281555106757729191938804819 : Int) * (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 : Int) = (17572331300107809348276699253936060430436838899354783188615328114604528039936429716940305092211250744160578743473289644275 : Int) * 3701969042389032351366369 * 688656357388326807163881285603562894777388000759275827459119887470563356416117523428216588282844377 := rfl
  have hBridge23 : ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH1) = N3.frac (17572331300107809348276699253936060430436838899354783188615328114604528039936429716940305092211250744160578743473289644275) (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 + (17572331300107809348276699253936060430436838899354783188615328114604528039936429716940305092211250744160578743473289644275 : Int) * 1) * (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 : Int) = (2566956847196091223645848377868778464633311248989371000552478396761220651635914571175623784944554314119683696927511028201388 : Int) * 1 * 2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH1)) = N3.frac (2566956847196091223645848377868778464633311248989371000552478396761220651635914571175623784944554314119683696927511028201388) (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2566956847196091223645848377868778464633311248989371000552478396761220651635914571175623784944554314119683696927511028201388 : Int) * 2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 = (2566956847196091223645848377868778464633311248989371000552478396761220651635914571175623784944554314119683696927511028201388 : Int) * 2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F02LogY ^ 2) * q11EdgeS002G000082F02LogH1)) = q11EdgeS002G000082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 0 5 q11EdgeS002G000082F02LogH1 q11EdgeS002G000082F02LogH0 q11EdgeS002G000082F02LogH1_exact hBridge32
theorem q11EdgeS002G000082F02LogP0_exact : (q11EdgeS002G000082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F02LogP0 := by
  have hBridge1 : q11EdgeS002G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082F02LogP1_exact : (q11EdgeS002G000082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F02LogP1 := by
  have hBridge1 : q11EdgeS002G000082F02LogP1 = N3.frac (75610199819937658240225) (3701969042389032351366369) := rfl
  have hBridge2 : q11EdgeS002G000082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt4 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge8 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge10 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75610199819937658240225 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1 * 3701969042389032351366369 := rfl
  have hBridge15 : (q11EdgeS002G000082F02LogP0 * (q11EdgeS002G000082F02LogY ^ 2)) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75610199819937658240225 : Int) * 3701969042389032351366369 = (75610199819937658240225 : Int) * 3701969042389032351366369 := rfl
  have hBridge19 : (q11EdgeS002G000082F02LogP0 * (q11EdgeS002G000082F02LogY ^ 2)) = q11EdgeS002G000082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 0 q11EdgeS002G000082F02LogP0 q11EdgeS002G000082F02LogP1 q11EdgeS002G000082F02LogP0_exact hBridge19
theorem q11EdgeS002G000082F02LogP2_exact : (q11EdgeS002G000082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F02LogP2 := by
  have hBridge1 : q11EdgeS002G000082F02LogP2 = N3.frac (5716902316810900686572567510014011843808050625) (13704574790806769206340875046306641987941264244161) := rfl
  have hBridge2 : q11EdgeS002G000082F02LogP1 = N3.frac (75610199819937658240225) (3701969042389032351366369) := rfl
  have hBridge3 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt4 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge8 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge10 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge9.trans hBridge8
  have hInt11 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13704574790806769206340875046306641987941264244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75610199819937658240225 : Int) * (75610199819937658240225 : Int) * (13704574790806769206340875046306641987941264244161 : Int) = (5716902316810900686572567510014011843808050625 : Int) * 3701969042389032351366369 * 3701969042389032351366369 := rfl
  have hBridge15 : (q11EdgeS002G000082F02LogP1 * (q11EdgeS002G000082F02LogY ^ 2)) = N3.frac (5716902316810900686572567510014011843808050625) (13704574790806769206340875046306641987941264244161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13704574790806769206340875046306641987941264244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13704574790806769206340875046306641987941264244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5716902316810900686572567510014011843808050625 : Int) * 13704574790806769206340875046306641987941264244161 = (5716902316810900686572567510014011843808050625 : Int) * 13704574790806769206340875046306641987941264244161 := rfl
  have hBridge19 : (q11EdgeS002G000082F02LogP1 * (q11EdgeS002G000082F02LogY ^ 2)) = q11EdgeS002G000082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 1 q11EdgeS002G000082F02LogP1 q11EdgeS002G000082F02LogP2 q11EdgeS002G000082F02LogP1_exact hBridge19
theorem q11EdgeS002G000082F02LogP3_exact : (q11EdgeS002G000082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F02LogP3 := by
  have hBridge1 : q11EdgeS002G000082F02LogP3 = N3.frac (432256126525136744315035254247895596938359074047675201186725211390625) (50733911614671808761256651493207785032355704395549973061060244892380021409) := rfl
  have hBridge2 : q11EdgeS002G000082F02LogP2 = N3.frac (5716902316810900686572567510014011843808050625) (13704574790806769206340875046306641987941264244161) := rfl
  have hBridge3 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt4 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge8 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge10 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge9.trans hBridge8
  have hInt11 : (13704574790806769206340875046306641987941264244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50733911614671808761256651493207785032355704395549973061060244892380021409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5716902316810900686572567510014011843808050625 : Int) * (75610199819937658240225 : Int) * (50733911614671808761256651493207785032355704395549973061060244892380021409 : Int) = (432256126525136744315035254247895596938359074047675201186725211390625 : Int) * 13704574790806769206340875046306641987941264244161 * 3701969042389032351366369 := rfl
  have hBridge15 : (q11EdgeS002G000082F02LogP2 * (q11EdgeS002G000082F02LogY ^ 2)) = N3.frac (432256126525136744315035254247895596938359074047675201186725211390625) (50733911614671808761256651493207785032355704395549973061060244892380021409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50733911614671808761256651493207785032355704395549973061060244892380021409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50733911614671808761256651493207785032355704395549973061060244892380021409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (432256126525136744315035254247895596938359074047675201186725211390625 : Int) * 50733911614671808761256651493207785032355704395549973061060244892380021409 = (432256126525136744315035254247895596938359074047675201186725211390625 : Int) * 50733911614671808761256651493207785032355704395549973061060244892380021409 := rfl
  have hBridge19 : (q11EdgeS002G000082F02LogP2 * (q11EdgeS002G000082F02LogY ^ 2)) = q11EdgeS002G000082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 2 q11EdgeS002G000082F02LogP2 q11EdgeS002G000082F02LogP3 q11EdgeS002G000082F02LogP2_exact hBridge19
theorem q11EdgeS002G000082F02LogP4_exact : (q11EdgeS002G000082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F02LogP4 := by
  have hBridge1 : q11EdgeS002G000082F02LogP4 = N3.frac (32682972099957843882882962523614776374266531456051286761310022760387288706640049562562890625) (187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921) := rfl
  have hBridge2 : q11EdgeS002G000082F02LogP3 = N3.frac (432256126525136744315035254247895596938359074047675201186725211390625) (50733911614671808761256651493207785032355704395549973061060244892380021409) := rfl
  have hBridge3 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt4 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge8 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge10 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge9.trans hBridge8
  have hInt11 : (50733911614671808761256651493207785032355704395549973061060244892380021409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (432256126525136744315035254247895596938359074047675201186725211390625 : Int) * (75610199819937658240225 : Int) * (187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921 : Int) = (32682972099957843882882962523614776374266531456051286761310022760387288706640049562562890625 : Int) * 50733911614671808761256651493207785032355704395549973061060244892380021409 * 3701969042389032351366369 := rfl
  have hBridge15 : (q11EdgeS002G000082F02LogP3 * (q11EdgeS002G000082F02LogY ^ 2)) = N3.frac (32682972099957843882882962523614776374266531456051286761310022760387288706640049562562890625) (187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32682972099957843882882962523614776374266531456051286761310022760387288706640049562562890625 : Int) * 187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921 = (32682972099957843882882962523614776374266531456051286761310022760387288706640049562562890625 : Int) * 187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921 := rfl
  have hBridge19 : (q11EdgeS002G000082F02LogP3 * (q11EdgeS002G000082F02LogY ^ 2)) = q11EdgeS002G000082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 3 q11EdgeS002G000082F02LogP3 q11EdgeS002G000082F02LogP4 q11EdgeS002G000082F02LogP3_exact hBridge19
theorem q11EdgeS002G000082F02LogP5_exact : (q11EdgeS002G000082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F02LogP5 := by
  have hBridge1 : q11EdgeS002G000082F02LogP5 = N3.frac (2471166051187260075565756874893111067478820029176988470594915835592277652493855661501570827055831297939326650390625) (695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849) := rfl
  have hBridge2 : q11EdgeS002G000082F02LogP4 = N3.frac (32682972099957843882882962523614776374266531456051286761310022760387288706640049562562890625) (187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921) := rfl
  have hBridge3 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt4 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge8 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge10 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge9.trans hBridge8
  have hInt11 : (187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32682972099957843882882962523614776374266531456051286761310022760387288706640049562562890625 : Int) * (75610199819937658240225 : Int) * (695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849 : Int) = (2471166051187260075565756874893111067478820029176988470594915835592277652493855661501570827055831297939326650390625 : Int) * 187815370196816401953785805164608062212014909297984316579759969310153642658941142753149978622593921 * 3701969042389032351366369 := rfl
  have hBridge15 : (q11EdgeS002G000082F02LogP4 * (q11EdgeS002G000082F02LogY ^ 2)) = N3.frac (2471166051187260075565756874893111067478820029176988470594915835592277652493855661501570827055831297939326650390625) (695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2471166051187260075565756874893111067478820029176988470594915835592277652493855661501570827055831297939326650390625 : Int) * 695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849 = (2471166051187260075565756874893111067478820029176988470594915835592277652493855661501570827055831297939326650390625 : Int) * 695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849 := rfl
  have hBridge19 : (q11EdgeS002G000082F02LogP4 * (q11EdgeS002G000082F02LogY ^ 2)) = q11EdgeS002G000082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 4 q11EdgeS002G000082F02LogP4 q11EdgeS002G000082F02LogP5 q11EdgeS002G000082F02LogP4_exact hBridge19
theorem q11EdgeS002G000082F02LogP6_exact : (q11EdgeS002G000082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F02LogP6 := by
  have hBridge1 : q11EdgeS002G000082F02LogP6 = N3.frac (186845358918515025711507925339035500191216444964919169994358370299022608459622110720115178598261212089116979566997377350123592246337890625) (2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281) := rfl
  have hBridge2 : q11EdgeS002G000082F02LogP5 = N3.frac (2471166051187260075565756874893111067478820029176988470594915835592277652493855661501570827055831297939326650390625) (695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849) := rfl
  have hBridge3 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hInt4 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge8 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge10 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge9.trans hBridge8
  have hInt11 : (695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2471166051187260075565756874893111067478820029176988470594915835592277652493855661501570827055831297939326650390625 : Int) * (75610199819937658240225 : Int) * (2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281 : Int) = (186845358918515025711507925339035500191216444964919169994358370299022608459622110720115178598261212089116979566997377350123592246337890625 : Int) * 695286686153450022081155912349502473873511202751822604735599018721804397344357674943277312687002653647869941322919383242849 * 3701969042389032351366369 := rfl
  have hBridge15 : (q11EdgeS002G000082F02LogP5 * (q11EdgeS002G000082F02LogY ^ 2)) = N3.frac (186845358918515025711507925339035500191216444964919169994358370299022608459622110720115178598261212089116979566997377350123592246337890625) (2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186845358918515025711507925339035500191216444964919169994358370299022608459622110720115178598261212089116979566997377350123592246337890625 : Int) * 2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281 = (186845358918515025711507925339035500191216444964919169994358370299022608459622110720115178598261212089116979566997377350123592246337890625 : Int) * 2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281 := rfl
  have hBridge19 : (q11EdgeS002G000082F02LogP5 * (q11EdgeS002G000082F02LogY ^ 2)) = q11EdgeS002G000082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02LogY ^ 2) 5 q11EdgeS002G000082F02LogP5 q11EdgeS002G000082F02LogP6 q11EdgeS002G000082F02LogP5_exact hBridge19
def q11EdgeS002G000082F02LogPositive : QI := ⟨((1747090111529 : Rat) / 549755813888), ((1747090111553 : Rat) / 549755813888)⟩
theorem q11EdgeS002G000082F02LogPositive_exact : logPos q11EdgeS002G000082F02LogArgument q11EdgeS002G000082F02LogK = q11EdgeS002G000082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082F02LogArgument q11EdgeS002G000082F02LogK q11EdgeS002G000082F02LogDown q11EdgeS002G000082F02LogUp q11EdgeS002G000082F02LogY q11EdgeS002G000082F02LogH0 q11EdgeS002G000082F02LogP6 q11EdgeS002G000082F02LogPositive
    q11EdgeS002G000082F02LogDown_exact q11EdgeS002G000082F02LogUp_exact q11EdgeS002G000082F02LogY_exact q11EdgeS002G000082F02LogH0_exact q11EdgeS002G000082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F02LogDown = N3.frac (824538538511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082F02LogUp = N3.frac (51533658657) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G000082F02LogY = N3.frac (-274973089265) (1924050166287) := rfl
  have hBridge7 : q11EdgeS002G000082F02LogH0 = N3.frac (2566956847196091223645848377868778464633311248989371000552478396761220651635914571175623784944554314119683696927511028201388) (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113) := rfl
  have hBridge8 : q11EdgeS002G000082F02LogP6 = N3.frac (186845358918515025711507925339035500191216444964919169994358370299022608459622110720115178598261212089116979566997377350123592246337890625) (2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (824538538511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824538538510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1924050166287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924050166286 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-274973089265 : Int) * 1 < (0 : Int) * 1924050166287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274973089264 rfl
  have hBridge16 : q11EdgeS002G000082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082F02LogY) = N3.frac (274973089265) (1924050166287) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-274973089265) (1924050166287))
  have hInt18 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-274973089265 : Int) * (2566956847196091223645848377868778464633311248989371000552478396761220651635914571175623784944554314119683696927511028201388 : Int) * (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 : Int) = (-705844054283453756998652944754367071212125139560882953171119006509607213132643805659788995009616096492072635088813696191892194920899820 : Int) * 1924050166287 * 2549384515895983414297571678614842404202874410090016217363863068646616123595978141458683479852343063375523118184037738557113 := rfl
  have hBridge22 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0) = N3.frac (-705844054283453756998652944754367071212125139560882953171119006509607213132643805659788995009616096492072635088813696191892194920899820) (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-705844054283453756998652944754367071212125139560882953171119006509607213132643805659788995009616096492072635088813696191892194920899820 : Int) * (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 : Int) = (-1411688108566907513997305889508734142424250279121765906342238013019214426265287611319577990019232192984145270177627392383784389841799640 : Int) * 1 * 4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) = N3.frac (-1411688108566907513997305889508734142424250279121765906342238013019214426265287611319577990019232192984145270177627392383784389841799640) (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4952370036083985832908706324351466058050744743858987842511062957963787982166471908576546650633038193988976999061300405499036079880052113713345769122567991741647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274973089265 : Int) * (186845358918515025711507925339035500191216444964919169994358370299022608459622110720115178598261212089116979566997377350123592246337890625 : Int) * (4952370036083985832908706324351466058050744743858987842511062957963787982166471908576546650633038193988976999061300405499036079880052113713345769122567991741647 : Int) = (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625 : Int) * 1924050166287 * 2573929787725331057626662895863710970900880187970335503488933805929914604869292382566214095706969601187143227283498126456164406259630201927298345281 := rfl
  have hBridge32 : ((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) = N3.frac (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625) (4952370036083985832908706324351466058050744743858987842511062957963787982166471908576546650633038193988976999061300405499036079880052113713345769122567991741647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1924050166287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-274973089265 : Int) * (-274973089265 : Int) * (3701969042389032351366369 : Int) = (75610199819937658240225 : Int) * 1924050166287 * 1924050166287 := rfl
  have hBridge37 : (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) = N3.frac (75610199819937658240225) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082F02LogY ^ 2) = (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogY) := pow_two q11EdgeS002G000082F02LogY
  have hBridge39 : (q11EdgeS002G000082F02LogY ^ 2) = N3.frac (75610199819937658240225) (3701969042389032351366369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3701969042389032351366369 - (75610199819937658240225 : Int) * 1) * (3701969042389032351366369 : Int) = (3626358842569094693126144 : Int) * 1 * 3701969042389032351366369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2)) = N3.frac (3626358842569094693126144) (3701969042389032351366369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4952370036083985832908706324351466058050744743858987842511062957963787982166471908576546650633038193988976999061300405499036079880052113713345769122567991741647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3701969042389032351366369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4851221246420165654429647147907899177447201675750330517400528684910116497471098499735043430519594971416223341975098302227934369155096455454545068129386571497472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3626358842569094693126144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625 : Int) * 3701969042389032351366369 * (4851221246420165654429647147907899177447201675750330517400528684910116497471098499735043430519594971416223341975098302227934369155096455454545068129386571497472 : Int) = (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625 : Int) * 4952370036083985832908706324351466058050744743858987842511062957963787982166471908576546650633038193988976999061300405499036079880052113713345769122567991741647 * (3626358842569094693126144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))) = N3.frac (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625) (4851221246420165654429647147907899177447201675750330517400528684910116497471098499735043430519594971416223341975098302227934369155096455454545068129386571497472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4851221246420165654429647147907899177447201675750330517400528684910116497471098499735043430519594971416223341975098302227934369155096455454545068129386571497472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625 : Int) * (2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736 : Int) = (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625 : Int) * 1 * 4851221246420165654429647147907899177447201675750330517400528684910116497471098499735043430519594971416223341975098302227934369155096455454545068129386571497472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2)))) = N3.frac (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625) (2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G000082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G000082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G000082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((51533658657 : Int) * 1099511627776 - (824538538511 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G000082F02LogUp - q11EdgeS002G000082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824538538511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (824538538511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (824538538511 : Int) = (1 : Int) * 1099511627776 * (824538538511 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082F02LogUp - q11EdgeS002G000082F02LogDown) / q11EdgeS002G000082F02LogDown) = N3.frac (1) (824538538511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1411688108566907513997305889508734142424250279121765906342238013019214426265287611319577990019232192984145270177627392383784389841799640 : Int) * 2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736 - (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625 : Int) * 4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431) * (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) = (-7678931483742019735495789550793497237417373873776796930691394968785019676763190566909511521974695510755023708185445869587441035025348737094614431498250988729115 : Int) * 4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 * 2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) = N3.frac (-7678931483742019735495789550793497237417373873776796930691394968785019676763190566909511521974695510755023708185445869587441035025348737094614431498250988729115) (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7678931483742019735495789550793497237417373873776796930691394968785019676763190566909511521974695510755023708185445869587441035025348737094614431498250988729115 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096) * (2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 : Int) = (8086476571087419655312966720786593490398167170471740118876874514758713263709343787878801470902775317452714374239708376830094984410826802711990862573895622345112284198208873941 : Int) * 26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) + ((q11EdgeS002G000082F02LogK : Rat) * L2.lo)) = N3.frac (8086476571087419655312966720786593490398167170471740118876874514758713263709343787878801470902775317452714374239708376830094984410826802711990862573895622345112284198208873941) (2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1411688108566907513997305889508734142424250279121765906342238013019214426265287611319577990019232192984145270177627392383784389841799640 : Int) * 2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736 + (51377445556651796026214238892005563983083284090274678724368413702633068458220814799209944435781097845567860357503150890116423689534730668179931640625 : Int) * 4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431) * (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) = (-7678931482611715933249450038216783981793251466148964680705352036848914575305263060828653596392076733167839555582952941722371715442787415924850356798292492635365 : Int) * 4905143701739169883074636801539189249632839376417072733657467474014219848644697087477997158150000485294246235067610564339896699096649431 * 2425610623210082827214823573953949588723600837875165258700264342455058248735549249867521715259797485708111670987549151113967184577548227727272534064693285748736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) = N3.frac (-7678931482611715933249450038216783981793251466148964680705352036848914575305263060828653596392076733167839555582952941722371715442787415924850356798292492635365) (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824538538511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7678931482611715933249450038216783981793251466148964680705352036848914575305263060828653596392076733167839555582952941722371715442787415924850356798292492635365 : Int) * 824538538511 + (1 : Int) * 26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096) * (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) = (-7678931482579356358033603464694873644785089376744249941306697530280550326319036161748129240939336459636188700752786541952894827292714133133469679090533887462629 : Int) * 26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 * 824538538511 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) + ((q11EdgeS002G000082F02LogUp - q11EdgeS002G000082F02LogDown) / q11EdgeS002G000082F02LogDown)) = N3.frac (-7678931482579356358033603464694873644785089376744249941306697530280550326319036161748129240939336459636188700752786541952894827292714133133469679090533887462629) (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7678931482579356358033603464694873644785089376744249941306697530280550326319036161748129240939336459636188700752786541952894827292714133133469679090533887462629 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096) * (2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 : Int) = (8086476571198299875496872767689743872261675375275208271568190688749688018011623159521525554299287755259945199832888860586016572320234399993676972837670709109589631512429124139 : Int) * 26681716855310911099363059313493445475959609216626817845702907767005640736091041748542738867857772342789228380863040662253639030353030504999997874711626143236096 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) + ((q11EdgeS002G000082F02LogUp - q11EdgeS002G000082F02LogDown) / q11EdgeS002G000082F02LogDown)) + ((q11EdgeS002G000082F02LogK : Rat) * L2.hi)) = N3.frac (8086476571198299875496872767689743872261675375275208271568190688749688018011623159521525554299287755259945199832888860586016572320234399993676972837670709109589631512429124139) (2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494180223058 : Int) * 2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 ≤ (8086476571087419655312966720786593490398167170471740118876874514758713263709343787878801470902775317452714374239708376830094984410826802711990862573895622345112284198208873941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54237776255199934084369510168288324313248111367046510410942759930625644230668826603268393265886747465915067002051053888227561931681808027008520014170439466162010516898185216 rfl
  have hInt115 : (8086476571087419655312966720786593490398167170471740118876874514758713263709343787878801470902775317452714374239708376830094984410826802711990862573895622345112284198208873941 : Int) * 1099511627776 < ((3494180223058 : Int)+1) * 2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2490329031998175224164823615889665078774330587423200247640253125442074163517271403627324226425749561470130425252496128409826087050655238119384099568160850133837989483101814783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) + ((q11EdgeS002G000082F02LogK : Rat) * L2.lo))) = N3.frac (3494180223058) 1099511627776 := root129_rdn_cert (3494180223058 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494180223106 : Int)-1) * 2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 < (8086476571198299875496872767689743872261675375275208271568190688749688018011623159521525554299287755259945199832888860586016572320234399993676972837670709109589631512429124139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373689170914395204704572770706372896589900004030210606697822583234585742075490047902380602617309378394011390466804887171134170809608529159721774810721107602971057901864484863 rfl
  have hInt119 : (8086476571198299875496872767689743872261675375275208271568190688749688018011623159521525554299287755259945199832888860586016572320234399993676972837670709109589631512429124139 : Int) * 1099511627776 ≤ (3494180223106 : Int) * 2544566808253375158249193126057953403087578698790246758051195885372699807747940230230592619691636308936045492254547182298053648982337046146392619582331289600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170877637338979953544620355351580506497678694760036151353373302138114065672450182328212017074326930542034101787742295126919478172728516986670844771610181997028942098135515136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) + ((q11EdgeS002G000082F02LogUp - q11EdgeS002G000082F02LogDown) / q11EdgeS002G000082F02LogDown)) + ((q11EdgeS002G000082F02LogK : Rat) * L2.hi))) = N3.frac (3494180223106) 1099511627776 := root129_rup_cert (3494180223106 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082F02LogPositive.lo = N3.frac (1747090111529) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G000082F02LogPositive.hi = N3.frac (1747090111553) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494180223058 : Int) * 549755813888 = (1747090111529 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) + ((q11EdgeS002G000082F02LogK : Rat) * L2.lo))) = q11EdgeS002G000082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494180223106 : Int) * 549755813888 = (1747090111553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082F02LogY * q11EdgeS002G000082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F02LogY) * q11EdgeS002G000082F02LogP6) / ((1 : Rat) - (q11EdgeS002G000082F02LogY ^ 2))))) + ((q11EdgeS002G000082F02LogUp - q11EdgeS002G000082F02LogDown) / q11EdgeS002G000082F02LogDown)) + ((q11EdgeS002G000082F02LogK : Rat) * L2.hi))) = q11EdgeS002G000082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082F02LogValue : QI := ⟨((1747090111529 : Rat) / 549755813888), ((1747090111553 : Rat) / 549755813888)⟩
theorem q11EdgeS002G000082F02LogValue_exact : logI q11EdgeS002G000082F02LogArgument = q11EdgeS002G000082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082F02LogArgument q11EdgeS002G000082F02LogK q11EdgeS002G000082F02LogPositive q11EdgeS002G000082F02LogValue q11EdgeS002G000082F02LogK_exact q11EdgeS002G000082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F02LogArgument = N3.frac (147589166933140992339841206019912039860761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (147589166933140992339841206019912039860761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147589166933140992339841206019912039860760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F02LogPositive.lo = N3.frac (1747090111529) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G000082F02LogPositive.hi = N3.frac (1747090111553) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G000082F02LogValue.lo = N3.frac (1747090111529) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G000082F02LogValue.hi = N3.frac (1747090111553) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1747090111529 : Int) * 549755813888 = (1747090111529 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G000082F02LogPositive.lo = q11EdgeS002G000082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747090111553 : Int) * 549755813888 = (1747090111553 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G000082F02LogPositive.hi = q11EdgeS002G000082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082F02AtanMagnitude : Rat := ((384014112394662994181 : Rat) / 11060217668750000000)
def q11EdgeS002G000082F02AtanReduced : Rat := ((11060217668750000000 : Rat) / 384014112394662994181)
def q11EdgeS002G000082F02AtanRatio : Rat := ((11060217668750000000 : Rat) / 384014112394662994181)
def q11EdgeS002G000082F02AtanDown : Rat := ((15833842481 : Rat) / 549755813888)
def q11EdgeS002G000082F02AtanUp : Rat := ((31667684963 : Rat) / 1099511627776)
def q11EdgeS002G000082F02AtanIndex : Nat := 0
theorem q11EdgeS002G000082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082F02AtanArgument = q11EdgeS002G000082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082F02AtanArgument = N3.frac (384014112394662994181) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (384014112394662994181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384014112394662994181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082F02AtanMagnitude = N3.frac (384014112394662994181) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384014112394662994181 : Int) * 11060217668750000000 = (384014112394662994181 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082F02AtanArgument = q11EdgeS002G000082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082F02AtanMagnitude = q11EdgeS002G000082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G000082F02AtanMagnitude = N3.frac (384014112394662994181) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (384014112394662994181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372953894725912994180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (384014112394662994181 : Int) = (11060217668750000000 : Int) * 1 * (384014112394662994181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082F02AtanMagnitude) = N3.frac (11060217668750000000) (384014112394662994181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082F02AtanReduced = N3.frac (11060217668750000000) (384014112394662994181) := rfl
  have hInt14 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 384014112394662994181 = (11060217668750000000 : Int) * 384014112394662994181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082F02AtanMagnitude) = q11EdgeS002G000082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082F02AtanIndex_exact : atIdx q11EdgeS002G000082F02AtanReduced = q11EdgeS002G000082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G000082F02AtanReduced = N3.frac (11060217668750000000) (384014112394662994181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (384014112394662994181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384014112394662994180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 384014112394662994181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295532371044662994180 rfl
  have hBridge13 : q11EdgeS002G000082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082F02AtanIndex]
theorem q11EdgeS002G000082F02AtanRatio_exact : (q11EdgeS002G000082F02AtanReduced - (q11EdgeS002G000082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082F02AtanReduced * ((q11EdgeS002G000082F02AtanIndex : Rat) / 4)) = q11EdgeS002G000082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G000082F02AtanReduced = N3.frac (11060217668750000000) (384014112394662994181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 384014112394662994181) * (384014112394662994181 : Int) = (11060217668750000000 : Int) * 384014112394662994181 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082F02AtanReduced - ((q11EdgeS002G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (384014112394662994181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384014112394662994181 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082F02AtanReduced * ((q11EdgeS002G000082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082F02AtanReduced * ((q11EdgeS002G000082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (384014112394662994181 : Int) = (11060217668750000000 : Int) * 384014112394662994181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F02AtanReduced - ((q11EdgeS002G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F02AtanReduced * ((q11EdgeS002G000082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (384014112394662994181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082F02AtanRatio = N3.frac (11060217668750000000) (384014112394662994181) := rfl
  have hInt35 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (384014112394662994181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 384014112394662994181 = (11060217668750000000 : Int) * 384014112394662994181 := rfl
  have hBridge38 : ((q11EdgeS002G000082F02AtanReduced - ((q11EdgeS002G000082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F02AtanReduced * ((q11EdgeS002G000082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082F02AtanDown_exact : rdn q11EdgeS002G000082F02AtanRatio = q11EdgeS002G000082F02AtanDown := by
  have hBridge1 : q11EdgeS002G000082F02AtanRatio = N3.frac (11060217668750000000) (384014112394662994181) := rfl
  have hInt2 : 0 < (384014112394662994181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31667684962 : Int) * 384014112394662994181 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 247941357316452793878 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((31667684962 : Int)+1) * 384014112394662994181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136072755078210200302 rfl
  have hBridge5 : (rdn q11EdgeS002G000082F02AtanRatio) = N3.frac (31667684962) 1099511627776 := root129_rdn_cert (31667684962 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31667684962 : Int) * 549755813888 = (15833842481 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082F02AtanRatio) = q11EdgeS002G000082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082F02AtanUp_exact : rup q11EdgeS002G000082F02AtanRatio = q11EdgeS002G000082F02AtanUp := by
  have hBridge1 : q11EdgeS002G000082F02AtanRatio = N3.frac (11060217668750000000) (384014112394662994181) := rfl
  have hInt2 : 0 < (384014112394662994181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31667684963 : Int)-1) * 384014112394662994181 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247941357316452793877 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (31667684963 : Int) * 384014112394662994181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136072755078210200303 rfl
  have hBridge5 : (rup q11EdgeS002G000082F02AtanRatio) = N3.frac (31667684963) 1099511627776 := root129_rup_cert (31667684963 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F02AtanUp = N3.frac (31667684963) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31667684963 : Int) * 1099511627776 = (31667684963 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082F02AtanRatio) = q11EdgeS002G000082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082F02AtanH0 : Rat := ((8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G000082F02AtanH1 : Rat := ((9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G000082F02AtanH2 : Rat := ((19120312251990728106169642582468689658405730092031825304352634165153167717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G000082F02AtanH3 : Rat := ((9037210849187400194905354946839457169507324456319 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G000082F02AtanH4 : Rat := ((3322289608830812148323735 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G000082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F02AtanP1 : Rat := ((250710567713120235361 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G000082F02AtanP2 : Rat := ((62855788763035046601599989455328034800321 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G000082F02AtanP3 : Rat := ((15758610484836480050855407952763900455342856064273510158350881 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G000082F02AtanP4 : Rat := ((3950850181023282833743061138318536468945229486451872761385080868060331638341703041 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G000082F02AtanP5 : Rat := ((990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G000082F02AtanP6 : Rat := ((248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G000082F02AtanH6_exact : hsum (-q11EdgeS002G000082F02AtanDown ^ 2) 6 0 = q11EdgeS002G000082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge8 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (-250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082F02AtanH5_exact : hsum (-q11EdgeS002G000082F02AtanDown ^ 2) 5 1 = q11EdgeS002G000082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge8 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (-250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-250710567713120235361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH6)) = q11EdgeS002G000082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F02AtanDown ^ 2) 5 0 q11EdgeS002G000082F02AtanH6 q11EdgeS002G000082F02AtanH5 q11EdgeS002G000082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fced6c888624ac0f : q11EdgeS002G000082F02AtanH4 = N3.frac (3322289608830812148323735) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanH4_exact : hsum (-q11EdgeS002G000082F02AtanDown ^ 2) 4 2 = q11EdgeS002G000082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge8 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (-250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F02AtanH4 = N3.frac (3322289608830812148323735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fced6c888624ac0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-250710567713120235361 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-250710567713120235361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH5) = N3.frac (-250710567713120235361) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-250710567713120235361 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322289608830812148323735 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH5)) = N3.frac (3322289608830812148323735) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322289608830812148323735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322289608830812148323735 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH5)) = q11EdgeS002G000082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F02AtanDown ^ 2) 4 1 q11EdgeS002G000082F02AtanH5 q11EdgeS002G000082F02AtanH4 q11EdgeS002G000082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4324d3ad44874182 : q11EdgeS002G000082F02AtanH3 = N3.frac (9037210849187400194905354946839457169507324456319) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanH3_exact : hsum (-q11EdgeS002G000082F02AtanDown ^ 2) 3 3 = q11EdgeS002G000082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge8 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (-250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F02AtanH3 = N3.frac (9037210849187400194905354946839457169507324456319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4324d3ad44874182
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F02AtanH4 = N3.frac (3322289608830812148323735) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fced6c888624ac0f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-250710567713120235361 : Int) * (3322289608830812148323735 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-832933113937373068563565084649144944822593335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH4) = N3.frac (-832933113937373068563565084649144944822593335) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-832933113937373068563565084649144944822593335 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037210849187400194905354946839457169507324456319 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH4)) = N3.frac (9037210849187400194905354946839457169507324456319) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037210849187400194905354946839457169507324456319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037210849187400194905354946839457169507324456319 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH4)) = q11EdgeS002G000082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F02AtanDown ^ 2) 3 2 q11EdgeS002G000082F02AtanH4 q11EdgeS002G000082F02AtanH3 q11EdgeS002G000082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_611406c74aa1141a : q11EdgeS002G000082F02AtanH2 = N3.frac (19120312251990728106169642582468689658405730092031825304352634165153167717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanH2_exact : hsum (-q11EdgeS002G000082F02AtanDown ^ 2) 2 4 = q11EdgeS002G000082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge8 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (-250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F02AtanH2 = N3.frac (19120312251990728106169642582468689658405730092031825304352634165153167717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_611406c74aa1141a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F02AtanH3 = N3.frac (9037210849187400194905354946839457169507324456319) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4324d3ad44874182
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-250710567713120235361 : Int) * (9037210849187400194905354946839457169507324456319 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2265724262542942519900133552644979157748795764897245311576596643696159 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH3) = N3.frac (-2265724262542942519900133552644979157748795764897245311576596643696159) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2265724262542942519900133552644979157748795764897245311576596643696159 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19120312251990728106169642582468689658405730092031825304352634165153167717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH3)) = N3.frac (19120312251990728106169642582468689658405730092031825304352634165153167717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19120312251990728106169642582468689658405730092031825304352634165153167717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19120312251990728106169642582468689658405730092031825304352634165153167717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH3)) = q11EdgeS002G000082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F02AtanDown ^ 2) 2 3 q11EdgeS002G000082F02AtanH3 q11EdgeS002G000082F02AtanH2 q11EdgeS002G000082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0734683173bf1134 : q11EdgeS002G000082F02AtanH1 = N3.frac (9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanH1_exact : hsum (-q11EdgeS002G000082F02AtanDown ^ 2) 1 5 = q11EdgeS002G000082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge8 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (-250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F02AtanH1 = N3.frac (9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0734683173bf1134
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F02AtanH2 = N3.frac (19120312251990728106169642582468689658405730092031825304352634165153167717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_611406c74aa1141a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-250710567713120235361 : Int) * (19120312251990728106169642582468689658405730092031825304352634165153167717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4793664339548723895556067257899522758609256729037822039359971931231508253769522245961747040837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH2) = N3.frac (-4793664339548723895556067257899522758609256729037822039359971931231508253769522245961747040837) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4793664339548723895556067257899522758609256729037822039359971931231508253769522245961747040837 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH2)) = N3.frac (9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH2)) = q11EdgeS002G000082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F02AtanDown ^ 2) 1 4 q11EdgeS002G000082F02AtanH2 q11EdgeS002G000082F02AtanH1 q11EdgeS002G000082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3cac0a408573bb1 : q11EdgeS002G000082F02AtanH0 = N3.frac (8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanH0_exact : hsum (-q11EdgeS002G000082F02AtanDown ^ 2) 0 6 = q11EdgeS002G000082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge8 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (-250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F02AtanH0 = N3.frac (8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a3cac0a408573bb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F02AtanH1 = N3.frac (9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0734683173bf1134
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-250710567713120235361 : Int) * (9632179095381744811910108271124259431796561537497266667370144157110423895170604834302949231130043 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2414889089317606146781225526097129895879938457795919577817140073230068756591655349531573562195670693344271252158050523 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH1) = N3.frac (-2414889089317606146781225526097129895879938457795919577817140073230068756591655349531573562195670693344271252158050523) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2414889089317606146781225526097129895879938457795919577817140073230068756591655349531573562195670693344271252158050523 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH1)) = N3.frac (8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F02AtanDown ^ 2)) * q11EdgeS002G000082F02AtanH1)) = q11EdgeS002G000082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F02AtanDown ^ 2) 0 5 q11EdgeS002G000082F02AtanH1 q11EdgeS002G000082F02AtanH0 q11EdgeS002G000082F02AtanH1_exact hBridge33
theorem q11EdgeS002G000082F02AtanP0_exact : (q11EdgeS002G000082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a3e7d5f4bf6a9f0f : q11EdgeS002G000082F02AtanP1 = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanP1_exact : (q11EdgeS002G000082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G000082F02AtanP1 = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a3e7d5f4bf6a9f0f
  have hBridge2 : q11EdgeS002G000082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge10 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (250710567713120235361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F02AtanP0 * (q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (250710567713120235361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (250710567713120235361 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F02AtanP0 * (q11EdgeS002G000082F02AtanDown ^ 2)) = q11EdgeS002G000082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02AtanDown ^ 2) 0 q11EdgeS002G000082F02AtanP0 q11EdgeS002G000082F02AtanP1 q11EdgeS002G000082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cbbf88f9d455100f : q11EdgeS002G000082F02AtanP2 = N3.frac (62855788763035046601599989455328034800321) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanP2_exact : (q11EdgeS002G000082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G000082F02AtanP2 = N3.frac (62855788763035046601599989455328034800321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbbf88f9d455100f
  have hBridge2 : q11EdgeS002G000082F02AtanP1 = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a3e7d5f4bf6a9f0f
  have hBridge3 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge10 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (250710567713120235361 : Int) * (250710567713120235361 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (62855788763035046601599989455328034800321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F02AtanP1 * (q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (62855788763035046601599989455328034800321) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62855788763035046601599989455328034800321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (62855788763035046601599989455328034800321 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F02AtanP1 * (q11EdgeS002G000082F02AtanDown ^ 2)) = q11EdgeS002G000082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02AtanDown ^ 2) 1 q11EdgeS002G000082F02AtanP1 q11EdgeS002G000082F02AtanP2 q11EdgeS002G000082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ad3c61e137d2a1c1 : q11EdgeS002G000082F02AtanP3 = N3.frac (15758610484836480050855407952763900455342856064273510158350881) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanP3_exact : (q11EdgeS002G000082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G000082F02AtanP3 = N3.frac (15758610484836480050855407952763900455342856064273510158350881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad3c61e137d2a1c1
  have hBridge2 : q11EdgeS002G000082F02AtanP2 = N3.frac (62855788763035046601599989455328034800321) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cbbf88f9d455100f
  have hBridge3 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge10 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62855788763035046601599989455328034800321 : Int) * (250710567713120235361 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15758610484836480050855407952763900455342856064273510158350881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F02AtanP2 * (q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (15758610484836480050855407952763900455342856064273510158350881) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15758610484836480050855407952763900455342856064273510158350881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15758610484836480050855407952763900455342856064273510158350881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F02AtanP2 * (q11EdgeS002G000082F02AtanDown ^ 2)) = q11EdgeS002G000082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02AtanDown ^ 2) 2 q11EdgeS002G000082F02AtanP2 q11EdgeS002G000082F02AtanP3 q11EdgeS002G000082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e0619a677612d281 : q11EdgeS002G000082F02AtanP4 = N3.frac (3950850181023282833743061138318536468945229486451872761385080868060331638341703041) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanP4_exact : (q11EdgeS002G000082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G000082F02AtanP4 = N3.frac (3950850181023282833743061138318536468945229486451872761385080868060331638341703041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e0619a677612d281
  have hBridge2 : q11EdgeS002G000082F02AtanP3 = N3.frac (15758610484836480050855407952763900455342856064273510158350881) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ad3c61e137d2a1c1
  have hBridge3 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge10 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15758610484836480050855407952763900455342856064273510158350881 : Int) * (250710567713120235361 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3950850181023282833743061138318536468945229486451872761385080868060331638341703041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F02AtanP3 * (q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (3950850181023282833743061138318536468945229486451872761385080868060331638341703041) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3950850181023282833743061138318536468945229486451872761385080868060331638341703041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3950850181023282833743061138318536468945229486451872761385080868060331638341703041 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F02AtanP3 * (q11EdgeS002G000082F02AtanDown ^ 2)) = q11EdgeS002G000082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02AtanDown ^ 2) 3 q11EdgeS002G000082F02AtanP3 q11EdgeS002G000082F02AtanP4 q11EdgeS002G000082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2def293256131a3e : q11EdgeS002G000082F02AtanP5 = N3.frac (990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanP5_exact : (q11EdgeS002G000082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G000082F02AtanP5 = N3.frac (990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2def293256131a3e
  have hBridge2 : q11EdgeS002G000082F02AtanP4 = N3.frac (3950850181023282833743061138318536468945229486451872761385080868060331638341703041) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e0619a677612d281
  have hBridge3 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge10 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3950850181023282833743061138318536468945229486451872761385080868060331638341703041 : Int) * (250710567713120235361 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F02AtanP4 * (q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F02AtanP4 * (q11EdgeS002G000082F02AtanDown ^ 2)) = q11EdgeS002G000082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02AtanDown ^ 2) 4 q11EdgeS002G000082F02AtanP4 q11EdgeS002G000082F02AtanP5 q11EdgeS002G000082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5ef05c441a0a795a : q11EdgeS002G000082F02AtanP6 = N3.frac (248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanP6_exact : (q11EdgeS002G000082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G000082F02AtanP6 = N3.frac (248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ef05c441a0a795a
  have hBridge2 : q11EdgeS002G000082F02AtanP5 = N3.frac (990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2def293256131a3e
  have hBridge3 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15833842481 : Int) * (15833842481 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (250710567713120235361 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F02AtanDown ^ 2) = (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanDown) := pow_two q11EdgeS002G000082F02AtanDown
  have hBridge10 : (q11EdgeS002G000082F02AtanDown ^ 2) = N3.frac (250710567713120235361) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (990519891833831090416462500523228496297763679016751757015425994170411796241889194636684251339489432801 : Int) * (250710567713120235361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F02AtanP5 * (q11EdgeS002G000082F02AtanDown ^ 2)) = N3.frac (248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F02AtanP5 * (q11EdgeS002G000082F02AtanDown ^ 2)) = q11EdgeS002G000082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F02AtanDown ^ 2) 5 q11EdgeS002G000082F02AtanP5 q11EdgeS002G000082F02AtanP6 q11EdgeS002G000082F02AtanP5_exact hBridge19
def q11EdgeS002G000082F02AtanSeries : QI := ⟨((543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Rat) / (45045 * 2 ^ 507)), ((543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G000082F02AtanShifted : QI := ⟨((543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Rat) / (45045 * 2 ^ 507)), ((543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G000082F02AtanPositive : QI := ⟨((555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971 : Rat) / (859165191650390625 * 2 ^ 507)), ((555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G000082F02AtanValue : QI := ⟨((1695449893309 : Rat) / 1099511627776), ((1695449893311 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_386cdc8d6ed51b7f : q11EdgeS002G000082F02AtanSeries.lo = N3.frac (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83f3adb741ef070e : q11EdgeS002G000082F02AtanSeries.hi = N3.frac (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanSeries_exact : atser q11EdgeS002G000082F02AtanRatio = q11EdgeS002G000082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082F02AtanRatio q11EdgeS002G000082F02AtanDown q11EdgeS002G000082F02AtanUp q11EdgeS002G000082F02AtanH0 q11EdgeS002G000082F02AtanP6 q11EdgeS002G000082F02AtanSeries
    q11EdgeS002G000082F02AtanDown_exact q11EdgeS002G000082F02AtanUp_exact q11EdgeS002G000082F02AtanH0_exact q11EdgeS002G000082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F02AtanDown = N3.frac (15833842481) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G000082F02AtanUp = N3.frac (31667684963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082F02AtanH0 = N3.frac (8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a3cac0a408573bb1
  have hBridge7 : q11EdgeS002G000082F02AtanP6 = N3.frac (248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5ef05c441a0a795a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15833842481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15833842481 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15833842481 : Int) * (8735374005023122103968218707081750667518603042160621533506396405252301191290629769837696111121083221811933551878281465637 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (138314536008158218157062080038089919259206163706738683262596944286709578125664480866899365159437504052262139266479550411878072325397 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanH0) = N3.frac (138314536008158218157062080038089919259206163706738683262596944286709578125664480866899365159437504052262139266479550411878072325397) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15833842481 : Int) * (248333804412798240854833468740523422859525023725739187417966948769553503929773983216843265419888917387905891999621513476161 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3932078341779710046129331931524285339048673816151142038865025776081306949925655736187433930724195442437723868373805156000352022595441 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanP6) = N3.frac (3932078341779710046129331931524285339048673816151142038865025776081306949925655736187433930724195442437723868373805156000352022595441) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3932078341779710046129331931524285339048673816151142038865025776081306949925655736187433930724195442437723868373805156000352022595441 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3932078341779710046129331931524285339048673816151142038865025776081306949925655736187433930724195442437723868373805156000352022595441 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanP6) / (13 : Rat)) = N3.frac (3932078341779710046129331931524285339048673816151142038865025776081306949925655736187433930724195442437723868373805156000352022595441) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((138314536008158218157062080038089919259206163706738683262596944286709578125664480866899365159437504052262139266479550411878072325397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3932078341779710046129331931524285339048673816151142038865025776081306949925655736187433930724195442437723868373805156000352022595441 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanH0) - ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanP6) / (13 : Rat))) = N3.frac (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((138314536008158218157062080038089919259206163706738683262596944286709578125664480866899365159437504052262139266479550411878072325397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3932078341779710046129331931524285339048673816151142038865025776081306949925655736187433930724195442437723868373805156000352022595441 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (543439044876909394485548558290586788280994453473257328899112542039013201103399878487707116019538614031036318406134127464377613777426781436876607295540246649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanH0) + ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanP6) / (13 : Rat))) = N3.frac (543439044876909394485548558290586788280994453473257328899112542039013201103399878487707116019538614031036318406134127464377613777426781436876607295540246649) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31667684963 : Int) * 549755813888 - (15833842481 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G000082F02AtanUp - q11EdgeS002G000082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((543439044876909394485548558290586788280994453473257328899112542039013201103399878487707116019538614031036318406134127464377613777426781436876607295540246649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanH0) + ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F02AtanUp - q11EdgeS002G000082F02AtanDown)) = N3.frac (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082F02AtanSeries.lo = N3.frac (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_386cdc8d6ed51b7f
  have hBridge52 : q11EdgeS002G000082F02AtanSeries.hi = N3.frac (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83f3adb741ef070e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanH0) - ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanP6) / (13 : Rat))) = q11EdgeS002G000082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanH0) + ((q11EdgeS002G000082F02AtanDown * q11EdgeS002G000082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F02AtanUp - q11EdgeS002G000082F02AtanDown)) = q11EdgeS002G000082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3463f3d7cd4c407d : q11EdgeS002G000082F02AtanShifted.lo = N3.frac (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c073bf419da0b29 : q11EdgeS002G000082F02AtanShifted.hi = N3.frac (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanShifted_exact : atanS q11EdgeS002G000082F02AtanReduced = q11EdgeS002G000082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082F02AtanReduced q11EdgeS002G000082F02AtanRatio q11EdgeS002G000082F02AtanIndex q11EdgeS002G000082F02AtanSeries q11EdgeS002G000082F02AtanShifted
    q11EdgeS002G000082F02AtanIndex_exact q11EdgeS002G000082F02AtanRatio_exact q11EdgeS002G000082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F02AtanSeries.lo = N3.frac (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_386cdc8d6ed51b7f
  have hBridge5 : q11EdgeS002G000082F02AtanSeries.hi = N3.frac (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_83f3adb741ef070e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082F02AtanSeries.lo) = N3.frac (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082F02AtanSeries.hi) = N3.frac (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082F02AtanShifted.lo = N3.frac (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3463f3d7cd4c407d
  have hBridge17 : q11EdgeS002G000082F02AtanShifted.hi = N3.frac (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c073bf419da0b29
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082F02AtanSeries.lo) = q11EdgeS002G000082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082F02AtanSeries.hi) = q11EdgeS002G000082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e0bccfe0c7e8ff95 : q11EdgeS002G000082F02AtanPositive.lo = N3.frac (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88d409dde06bea1a : q11EdgeS002G000082F02AtanPositive.hi = N3.frac (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F02AtanPositive_exact : atanP q11EdgeS002G000082F02AtanMagnitude = q11EdgeS002G000082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082F02AtanMagnitude q11EdgeS002G000082F02AtanReduced q11EdgeS002G000082F02AtanShifted q11EdgeS002G000082F02AtanPositive
    q11EdgeS002G000082F02AtanReduced_exact q11EdgeS002G000082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F02AtanMagnitude = N3.frac (384014112394662994181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (384014112394662994181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372953894725912994180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082F02AtanShifted.lo = N3.frac (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3463f3d7cd4c407d
  have hBridge24 : q11EdgeS002G000082F02AtanShifted.hi = N3.frac (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8c073bf419da0b29
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (543439044894074819711254597116585817482170378307540239462631051010015486900070394842093876561325624335295961453118307653875143236450884716231287570396428409 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F02AtanShifted.hi) = N3.frac (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (543439044876909394458299255382053397661318183187794031499505232493085786774065249859463658856553819779257401266215453048284187369596311705794167778953840519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F02AtanShifted.lo) = N3.frac (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082F02AtanPositive.lo = N3.frac (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0bccfe0c7e8ff95
  have hBridge46 : q11EdgeS002G000082F02AtanPositive.hi = N3.frac (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88d409dde06bea1a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F02AtanShifted.hi) = q11EdgeS002G000082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F02AtanShifted.lo) = q11EdgeS002G000082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082F02AtanValue_exact : atanI q11EdgeS002G000082F02AtanArgument = q11EdgeS002G000082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082F02AtanArgument q11EdgeS002G000082F02AtanMagnitude q11EdgeS002G000082F02AtanPositive q11EdgeS002G000082F02AtanValue
    q11EdgeS002G000082F02AtanMagnitude_exact q11EdgeS002G000082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F02AtanArgument = N3.frac (384014112394662994181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (384014112394662994181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384014112394662994181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F02AtanPositive.lo = N3.frac (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0bccfe0c7e8ff95
  have hBridge10 : q11EdgeS002G000082F02AtanPositive.hi = N3.frac (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88d409dde06bea1a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1695449893309 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 177009672419112587463532473496673254603607813152214841992810593997289963955244602447568638027201759511124211289929501863397357626670558763944116321741905742201263275114496 rfl
  have hInt13 : (555097930288989281666834740572950824878454277487284197895693403761500062379004434976519045572176555358269698635561631263565411616363643596741896449322332384007657952444971 : Int) * 1099511627776 < ((1695449893309 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 182975386010286119896682687376371676577052931388824839262743262633301703181104433989728484308785429841565463237721727137115804778381705713807796581733294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G000082F02AtanPositive.lo) = N3.frac (1695449893309) 1099511627776 := root129_rdn_cert (1695449893309 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1695449893311 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 177009674969610676239631859057728767986183751654198490089131512016728796646706702465590978328576829576280900925815914662169443803266384411288576016598847210190240871350271 rfl
  have hInt17 : (555097930289316686172513361195422609747897950397052296696401200787827119384487319482271609805852757872228770310376768752336133774914500697906669288619676757887201208368597 : Int) * 1099511627776 ≤ (1695449893311 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182975383459788031120583301815316163194476992886841191166422344613862870489642333971706144007410359776408773601835314338343718601785880066463336886876352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G000082F02AtanPositive.hi) = N3.frac (1695449893311) 1099511627776 := root129_rup_cert (1695449893311 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082F02AtanValue.lo = N3.frac (1695449893309) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082F02AtanValue.hi = N3.frac (1695449893311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695449893309 : Int) * 1099511627776 = (1695449893309 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082F02AtanPositive.lo) = q11EdgeS002G000082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695449893311 : Int) * 1099511627776 = (1695449893311 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082F02AtanPositive.hi) = q11EdgeS002G000082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082F02 : EV := ⟨⟨((1705043994989 : Rat) / 549755813888), ((3410087990097 : Rat) / 1099511627776)⟩, ⟨((1747090111529 : Rat) / 1099511627776), ((1747090111553 : Rat) / 1099511627776)⟩, ⟨((1695449893309 : Rat) / 1099511627776), ((1695449893311 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G000082F02AtU_exact : edge q11EdgeS002G000082F02U q11EdgeS002G000082Y = q11EdgeS002G000082F02 := by
  refine q11Edge082_exact q11EdgeS002G000082F02U q11EdgeS002G000082Y q11EdgeS002G000082F02LogArgument q11EdgeS002G000082F02AtanArgument q11EdgeS002G000082F02LogValue q11EdgeS002G000082F02AtanValue q11EdgeS002G000082F02
    q11EdgeS002G000082F02LogArgument_exact q11EdgeS002G000082F02AtanArgument_exact q11EdgeS002G000082F02LogValue_exact q11EdgeS002G000082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F02U = N3.frac (384014112394662994181) (78423583877207845000) := rfl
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
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (384014112394662994181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384014112394662994181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082F02LogValue.lo = N3.frac (1747090111529) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G000082F02LogValue.hi = N3.frac (1747090111553) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1747090111529 : Int) * (1099511627776 : Int) = (1747090111529 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.lo) = N3.frac (1747090111529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747090111553 : Int) * (1099511627776 : Int) = (1747090111553 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.hi) = N3.frac (1747090111553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082F02AtanValue.lo = N3.frac (1695449893309) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082F02AtanValue.hi = N3.frac (1695449893311) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1747090111529 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647578483753 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.lo) - (1 : Rat)) = N3.frac (647578483753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (384014112394662994181 : Int) * (647578483753 : Int) * (86227642364856466961827102720000 : Int) = (248679276644289985701151042041293 : Int) * 78423583877207845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.lo) - (1 : Rat))) = N3.frac (248679276644289985701151042041293) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1695449893309 : Int) * (1077845529560705837022838784 : Int) = (234400560830706302542421875 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082F02AtanValue.lo) = N3.frac (234400560830706302542421875) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((248679276644289985701151042041293 : Int) * 1077845529560705837022838784 + (234400560830706302542421875 : Int) * 86227642364856466961827102720000) * (86227642364856466961827102720000 : Int) = (267431321510746489904544792041293 : Int) * 86227642364856466961827102720000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F02AtanValue.lo)) = N3.frac (267431321510746489904544792041293) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747090111553 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647578483777 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.hi) - (1 : Rat)) = N3.frac (647578483777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (384014112394662994181 : Int) * (647578483777 : Int) * (86227642364856466961827102720000 : Int) = (248679276653506324398622953901637 : Int) * 78423583877207845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.hi) - (1 : Rat))) = N3.frac (248679276653506324398622953901637) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (1695449893311 : Int) * (1077845529560705837022838784 : Int) = (234400560830982807984140625 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082F02AtanValue.hi) = N3.frac (234400560830982807984140625) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((248679276653506324398622953901637 : Int) * 1077845529560705837022838784 + (234400560830982807984140625 : Int) * 86227642364856466961827102720000) * (86227642364856466961827102720000 : Int) = (267431321519984949037354203901637 : Int) * 86227642364856466961827102720000 * 1077845529560705837022838784 := rfl
  have hBridge77 : ((q11EdgeS002G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F02AtanValue.hi)) = N3.frac (267431321519984949037354203901637) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86227642364856466961827102720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3410087989978 : Int) * 86227642364856466961827102720000 ≤ (267431321510746489904544792041293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52448663492845988817339697594368 rfl
  have hInt80 : (267431321510746489904544792041293 : Int) * 1099511627776 < ((3410087989978 : Int)+1) * 86227642364856466961827102720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33778978872010478144487405125631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F02AtanValue.lo))) = N3.frac (3410087989978) 1099511627776 := root129_rdn_cert (3410087989978 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86227642364856466961827102720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3410087990097 : Int)-1) * 86227642364856466961827102720000 < (267431321519984949037354203901637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35380103697112689861773399949311 rfl
  have hInt84 : (267431321519984949037354203901637 : Int) * 1099511627776 ≤ (3410087990097 : Int) * 86227642364856466961827102720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50847538667743777100053702770688 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F02AtanValue.hi))) = N3.frac (3410087990097) 1099511627776 := root129_rup_cert (3410087990097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082F02.g.lo = N3.frac (1705043994989) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3410087989978 : Int) * 549755813888 = (1705043994989 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F02AtanValue.lo))) = q11EdgeS002G000082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082F02.g.hi = N3.frac (3410087990097) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3410087990097 : Int) * 1099511627776 = (3410087990097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F02AtanValue.hi))) = q11EdgeS002G000082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082F02.l.lo = N3.frac (1747090111529) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747090111529 : Int) * 1099511627776 = (1747090111529 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.lo) = q11EdgeS002G000082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082F02.l.hi = N3.frac (1747090111553) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747090111553 : Int) * 1099511627776 = (1747090111553 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F02LogValue.hi) = q11EdgeS002G000082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082F02.a.lo = N3.frac (1695449893309) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695449893309 : Int) * 1099511627776 = (1695449893309 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082F02AtanValue.lo = q11EdgeS002G000082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082F02.a.hi = N3.frac (1695449893311) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695449893311 : Int) * 1099511627776 = (1695449893311 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G000082F02AtanValue.hi = q11EdgeS002G000082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082F02_exact : edge (q11EdgeS002G000082X + frequencyEdge 2) q11EdgeS002G000082Y = q11EdgeS002G000082F02 := by
  rw [q11EdgeS002G000082F02U_exact]
  exact q11EdgeS002G000082F02AtU_exact

end Li2Lean.P0.Q11Data
end
