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
def q11EdgeS002G000082E0U : Rat := ((187955152701643381681 : Rat) / 78423583877207845000)
def q11EdgeS002G000082E0LogArgument : Rat := ((35449467841978211084322738580749446385761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082E0AtanArgument : Rat := ((187955152701643381681 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082E0U_exact : q11EdgeS002G000082X = q11EdgeS002G000082E0U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082E0U = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187955152701643381681 : Int) * 78423583877207845000 = (187955152701643381681 : Int) * 78423583877207845000 := rfl
  have hBridge6 : q11EdgeS002G000082X = q11EdgeS002G000082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G000082E0LogArgument_exact : q11EdgeS002G000082E0U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082E0LogArgument := by
  have hBridge1 : q11EdgeS002G000082E0U = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187955152701643381681 : Int) * (187955152701643381681 : Int) * (6150258508145454250710873329544025000000 : Int) = (35327139427098081399596176080749446385761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082E0U * q11EdgeS002G000082E0U) = N3.frac (35327139427098081399596176080749446385761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0U ^ 2) = (q11EdgeS002G000082E0U * q11EdgeS002G000082E0U) := pow_two q11EdgeS002G000082E0U
  have hBridge8 : (q11EdgeS002G000082E0U ^ 2) = N3.frac (35327139427098081399596176080749446385761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35327139427098081399596176080749446385761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (35449467841978211084322738580749446385761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082E0U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (35449467841978211084322738580749446385761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082E0LogArgument = N3.frac (35449467841978211084322738580749446385761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35449467841978211084322738580749446385761 : Int) * 6150258508145454250710873329544025000000 = (35449467841978211084322738580749446385761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082E0U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082E0AtanArgument_exact : q11EdgeS002G000082E0U / q11EdgeS002G000082Y = q11EdgeS002G000082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G000082E0U = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187955152701643381681 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (187955152701643381681 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082E0U / q11EdgeS002G000082Y) = N3.frac (187955152701643381681) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082E0AtanArgument = N3.frac (187955152701643381681) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187955152701643381681 : Int) * 11060217668750000000 = (187955152701643381681 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082E0U / q11EdgeS002G000082Y) = q11EdgeS002G000082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082E0LogK : Int := 3
def q11EdgeS002G000082E0LogDown : Rat := ((198046055905 : Rat) / 274877906944)
def q11EdgeS002G000082E0LogUp : Rat := ((792184223621 : Rat) / 1099511627776)
def q11EdgeS002G000082E0LogY : Rat := ((-76831851039 : Rat) / 472923962849)
theorem q11EdgeS002G000082E0LogK_exact : logRed q11EdgeS002G000082E0LogArgument = q11EdgeS002G000082E0LogK := by
  have hBridge1 : q11EdgeS002G000082E0LogArgument = N3.frac (35449467841978211084322738580749446385761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1317763617078710168065777962212042424159 : Int) * 35449467841978211084322738580749446385761 + (7595456175556228190096154160761712472140 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082E0LogArgument.num = (35449467841978211084322738580749446385761 : Int) ∧ q11EdgeS002G000082E0LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (-1317763617078710168065777962212042424159) (7595456175556228190096154160761712472140) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35449467841978211084322738580749446385761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35449467841978211084322738580749446385761 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35449467841978211084322738580749446385761 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6150258508145454250710873329544025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6150258508145454250710873329544025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6150258508145454250710873329544025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24601034032581817002843493318176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35449467841978211084322738580749446385761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (35449467841978211084322738580749446385761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082E0LogArgument / pow2z (2 : Int)) = N3.frac (35449467841978211084322738580749446385761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24601034032581817002843493318176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24601034032581817002843493318176099999999 rfl
  have hInt41 : (4 : Int) * 24601034032581817002843493318176100000000 < (35449467841978211084322738580749446385761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7944267395607365241594242469543939157282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G000082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G000082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35449467841978211084322738580749446385761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G000082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G000082E0LogDown_exact : rdn (q11EdgeS002G000082E0LogArgument / pow2z q11EdgeS002G000082E0LogK) = q11EdgeS002G000082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogArgument = N3.frac (35449467841978211084322738580749446385761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49202068065163634005686986636352200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35449467841978211084322738580749446385761 : Int) * 1 * (49202068065163634005686986636352200000000 : Int) = (35449467841978211084322738580749446385761 : Int) * 6150258508145454250710873329544025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082E0LogArgument / pow2z q11EdgeS002G000082E0LogK) = N3.frac (35449467841978211084322738580749446385761) (49202068065163634005686986636352200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49202068065163634005686986636352200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792184223620 : Int) * 49202068065163634005686986636352200000000 ≤ (35449467841978211084322738580749446385761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26379840195244118193956987739953138497536 rfl
  have hInt18 : (35449467841978211084322738580749446385761 : Int) * 1099511627776 < ((792184223620 : Int)+1) * 49202068065163634005686986636352200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22822227869919515811729998896399061502463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082E0LogArgument / pow2z q11EdgeS002G000082E0LogK)) = N3.frac (792184223620) 1099511627776 := root129_rdn_cert (792184223620 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082E0LogDown = N3.frac (198046055905) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792184223620 : Int) * 274877906944 = (198046055905 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082E0LogArgument / pow2z q11EdgeS002G000082E0LogK)) = q11EdgeS002G000082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082E0LogUp_exact : rup (q11EdgeS002G000082E0LogArgument / pow2z q11EdgeS002G000082E0LogK) = q11EdgeS002G000082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G000082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G000082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogArgument = N3.frac (35449467841978211084322738580749446385761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49202068065163634005686986636352200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35449467841978211084322738580749446385761 : Int) * 1 * (49202068065163634005686986636352200000000 : Int) = (35449467841978211084322738580749446385761 : Int) * 6150258508145454250710873329544025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082E0LogArgument / pow2z q11EdgeS002G000082E0LogK) = N3.frac (35449467841978211084322738580749446385761) (49202068065163634005686986636352200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49202068065163634005686986636352200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792184223621 : Int)-1) * 49202068065163634005686986636352200000000 < (35449467841978211084322738580749446385761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26379840195244118193956987739953138497535 rfl
  have hInt18 : (35449467841978211084322738580749446385761 : Int) * 1099511627776 ≤ (792184223621 : Int) * 49202068065163634005686986636352200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22822227869919515811729998896399061502464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082E0LogArgument / pow2z q11EdgeS002G000082E0LogK)) = N3.frac (792184223621) 1099511627776 := root129_rup_cert (792184223621 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082E0LogUp = N3.frac (792184223621) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792184223621 : Int) * 1099511627776 = (792184223621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082E0LogArgument / pow2z q11EdgeS002G000082E0LogK)) = q11EdgeS002G000082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082E0LogY_exact : logCoordinate q11EdgeS002G000082E0LogDown = q11EdgeS002G000082E0LogY := by
  have hBridge1 : q11EdgeS002G000082E0LogDown = N3.frac (198046055905) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((198046055905 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-76831851039 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082E0LogDown - (1 : Rat)) = N3.frac (-76831851039) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((198046055905 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (472923962849 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082E0LogDown + (1 : Rat)) = N3.frac (472923962849) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-76831851039 : Int) * 274877906944 * (472923962849 : Int) = (-76831851039 : Int) * 274877906944 * (472923962849 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082E0LogDown - (1 : Rat)) / (q11EdgeS002G000082E0LogDown + (1 : Rat))) = N3.frac (-76831851039) (472923962849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082E0LogDown = ((q11EdgeS002G000082E0LogDown - (1 : Rat)) / (q11EdgeS002G000082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082E0LogDown = N3.frac (-76831851039) (472923962849) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt23 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-76831851039 : Int) * 472923962849 = (-76831851039 : Int) * 472923962849 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082E0LogDown = q11EdgeS002G000082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082E0LogH0 : Rat := ((217389832399808245335304611218151697103360444339653551152762608389365061458927262819306691193859628750424847314710151692 : Rat) / 215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385)
def q11EdgeS002G000082E0LogH1 : Rat := ((978915657952529600007239636797972819972301332422267573454032200698998582532597815280704253226401 : Rat) / 2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155)
def q11EdgeS002G000082E0LogH2 : Rat := ((878048517613187634455551005838156975902042570810270789787971319193640032 : Rat) / 4307334999785543210948404893481384358547342635897253456131560507434504385)
def q11EdgeS002G000082E0LogH3 : Rat := ((561786994047823978142888327489095218591620701111 : Rat) / 3851731501702097018893750780751132954931786787277)
def q11EdgeS002G000082E0LogH4 : Rat := ((2513356021011537422580500 : Rat) / 22142050389043430887483299)
def q11EdgeS002G000082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082E0LogP1 : Rat := ((5903133334079085379521 : Rat) / 223657074636802332196801)
def q11EdgeS002G000082E0LogP2 : Rat := ((34846983159915658636171166603281980606189441 : Rat) / 50022487035092169076542217931832895518594633601)
def q11EdgeS002G000082E0LogP3 : Rat := ((205706387883390664012110817403093691487076291766347347583107837761 : Rat) / 11187883116326086262203649073977621710512578275057801184757300019310401)
def q11EdgeS002G000082E0LogP4 : Rat := ((1214312235347445501429937532469895665477105284357811082341351119843144810611998379892481 : Rat) / 2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201)
def q11EdgeS002G000082E0LogP5 : Rat := ((7168247034459592955228855512239199212326717177131673112393760676352082517497518038034711487211687995059281601 : Rat) / 559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001)
def q11EdgeS002G000082E0LogP6 : Rat := ((42315118016031973387303546246972313851348297797356344746364625332475735681239987088303985566445548588979947208112290592308697493121 : Rat) / 125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801)
theorem q11EdgeS002G000082E0LogH6_exact : hsum (q11EdgeS002G000082E0LogY ^ 2) 6 0 = q11EdgeS002G000082E0LogH6 := by
  have hBridge1 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt2 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge6 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge8 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082E0LogH5_exact : hsum (q11EdgeS002G000082E0LogY ^ 2) 5 1 = q11EdgeS002G000082E0LogH5 := by
  have hBridge1 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt2 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge6 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge8 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5903133334079085379521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 223657074636802332196801 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH6)) = q11EdgeS002G000082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 5 0 q11EdgeS002G000082E0LogH6 q11EdgeS002G000082E0LogH5 q11EdgeS002G000082E0LogH6_exact hBridge32
theorem q11EdgeS002G000082E0LogH4_exact : hsum (q11EdgeS002G000082E0LogY ^ 2) 4 2 = q11EdgeS002G000082E0LogH4 := by
  have hBridge1 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt2 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge6 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge8 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogH4 = N3.frac (2513356021011537422580500) (22142050389043430887483299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2460227821004825654164811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5903133334079085379521 : Int) * (1 : Int) * (2460227821004825654164811 : Int) = (5903133334079085379521 : Int) * 223657074636802332196801 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH5) = N3.frac (5903133334079085379521) (2460227821004825654164811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2460227821004825654164811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22142050389043430887483299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2460227821004825654164811 + (5903133334079085379521 : Int) * 9) * (22142050389043430887483299 : Int) = (2513356021011537422580500 : Int) * 9 * 2460227821004825654164811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH5)) = N3.frac (2513356021011537422580500) (22142050389043430887483299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22142050389043430887483299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22142050389043430887483299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2513356021011537422580500 : Int) * 22142050389043430887483299 = (2513356021011537422580500 : Int) * 22142050389043430887483299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH5)) = q11EdgeS002G000082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 4 1 q11EdgeS002G000082E0LogH5 q11EdgeS002G000082E0LogH4 q11EdgeS002G000082E0LogH5_exact hBridge32
theorem q11EdgeS002G000082E0LogH3_exact : hsum (q11EdgeS002G000082E0LogY ^ 2) 3 3 = q11EdgeS002G000082E0LogH3 := by
  have hBridge1 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt2 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge6 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge8 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogH3 = N3.frac (561786994047823978142888327489095218591620701111) (3851731501702097018893750780751132954931786787277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082E0LogH4 = N3.frac (2513356021011537422580500) (22142050389043430887483299) := rfl
  have hInt19 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22142050389043430887483299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (550247357386013859841964397250161850704540969611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5903133334079085379521 : Int) * (2513356021011537422580500 : Int) * (550247357386013859841964397250161850704540969611 : Int) = (1648519523115731185846275748419052555297104500 : Int) * 223657074636802332196801 * 22142050389043430887483299 := rfl
  have hBridge23 : ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH4) = N3.frac (1648519523115731185846275748419052555297104500) (550247357386013859841964397250161850704540969611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (550247357386013859841964397250161850704540969611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3851731501702097018893750780751132954931786787277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 550247357386013859841964397250161850704540969611 + (1648519523115731185846275748419052555297104500 : Int) * 7) * (3851731501702097018893750780751132954931786787277 : Int) = (561786994047823978142888327489095218591620701111 : Int) * 7 * 550247357386013859841964397250161850704540969611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH4)) = N3.frac (561786994047823978142888327489095218591620701111) (3851731501702097018893750780751132954931786787277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3851731501702097018893750780751132954931786787277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3851731501702097018893750780751132954931786787277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (561786994047823978142888327489095218591620701111 : Int) * 3851731501702097018893750780751132954931786787277 = (561786994047823978142888327489095218591620701111 : Int) * 3851731501702097018893750780751132954931786787277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH4)) = q11EdgeS002G000082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 3 2 q11EdgeS002G000082E0LogH4 q11EdgeS002G000082E0LogH3 q11EdgeS002G000082E0LogH4_exact hBridge32
theorem q11EdgeS002G000082E0LogH2_exact : hsum (q11EdgeS002G000082E0LogY ^ 2) 2 4 = q11EdgeS002G000082E0LogH2 := by
  have hBridge1 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt2 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge6 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge8 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogH2 = N3.frac (878048517613187634455551005838156975902042570810270789787971319193640032) (4307334999785543210948404893481384358547342635897253456131560507434504385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082E0LogH3 = N3.frac (561786994047823978142888327489095218591620701111) (3851731501702097018893750780751132954931786787277) := rfl
  have hInt19 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3851731501702097018893750780751132954931786787277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (861466999957108642189680978696276871709468527179450691226312101486900877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5903133334079085379521 : Int) * (561786994047823978142888327489095218591620701111 : Int) * (861466999957108642189680978696276871709468527179450691226312101486900877 : Int) = (3316303531215798453174005428376020838514808726164019712331843541347831 : Int) * 223657074636802332196801 * 3851731501702097018893750780751132954931786787277 := rfl
  have hBridge23 : ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH3) = N3.frac (3316303531215798453174005428376020838514808726164019712331843541347831) (861466999957108642189680978696276871709468527179450691226312101486900877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (861466999957108642189680978696276871709468527179450691226312101486900877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4307334999785543210948404893481384358547342635897253456131560507434504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 861466999957108642189680978696276871709468527179450691226312101486900877 + (3316303531215798453174005428376020838514808726164019712331843541347831 : Int) * 5) * (4307334999785543210948404893481384358547342635897253456131560507434504385 : Int) = (878048517613187634455551005838156975902042570810270789787971319193640032 : Int) * 5 * 861466999957108642189680978696276871709468527179450691226312101486900877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH3)) = N3.frac (878048517613187634455551005838156975902042570810270789787971319193640032) (4307334999785543210948404893481384358547342635897253456131560507434504385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4307334999785543210948404893481384358547342635897253456131560507434504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4307334999785543210948404893481384358547342635897253456131560507434504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (878048517613187634455551005838156975902042570810270789787971319193640032 : Int) * 4307334999785543210948404893481384358547342635897253456131560507434504385 = (878048517613187634455551005838156975902042570810270789787971319193640032 : Int) * 4307334999785543210948404893481384358547342635897253456131560507434504385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH3)) = q11EdgeS002G000082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 2 3 q11EdgeS002G000082E0LogH3 q11EdgeS002G000082E0LogH2 q11EdgeS002G000082E0LogH3_exact hBridge32
theorem q11EdgeS002G000082E0LogH1_exact : hsum (q11EdgeS002G000082E0LogY ^ 2) 1 5 = q11EdgeS002G000082E0LogH1 := by
  have hBridge1 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt2 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge6 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge8 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogH1 = N3.frac (978915657952529600007239636797972819972301332422267573454032200698998582532597815280704253226401) (2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082E0LogH2 = N3.frac (878048517613187634455551005838156975902042570810270789787971319193640032) (4307334999785543210948404893481384358547342635897253456131560507434504385) := rfl
  have hInt19 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4307334999785543210948404893481384358547342635897253456131560507434504385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (963365945532746195477626255354834956409079733973528918723645673493609304742812459055843717472385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5903133334079085379521 : Int) * (878048517613187634455551005838156975902042570810270789787971319193640032 : Int) * (963365945532746195477626255354834956409079733973528918723645673493609304742812459055843717472385 : Int) = (5183237473261134843204460481045954521073866149579551576795509068463092596595118741620178584672 : Int) * 223657074636802332196801 * 4307334999785543210948404893481384358547342635897253456131560507434504385 := rfl
  have hBridge23 : ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH2) = N3.frac (5183237473261134843204460481045954521073866149579551576795509068463092596595118741620178584672) (963365945532746195477626255354834956409079733973528918723645673493609304742812459055843717472385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (963365945532746195477626255354834956409079733973528918723645673493609304742812459055843717472385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 963365945532746195477626255354834956409079733973528918723645673493609304742812459055843717472385 + (5183237473261134843204460481045954521073866149579551576795509068463092596595118741620178584672 : Int) * 3) * (2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155 : Int) = (978915657952529600007239636797972819972301332422267573454032200698998582532597815280704253226401 : Int) * 3 * 963365945532746195477626255354834956409079733973528918723645673493609304742812459055843717472385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH2)) = N3.frac (978915657952529600007239636797972819972301332422267573454032200698998582532597815280704253226401) (2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (978915657952529600007239636797972819972301332422267573454032200698998582532597815280704253226401 : Int) * 2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155 = (978915657952529600007239636797972819972301332422267573454032200698998582532597815280704253226401 : Int) * 2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH2)) = q11EdgeS002G000082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 1 4 q11EdgeS002G000082E0LogH2 q11EdgeS002G000082E0LogH1 q11EdgeS002G000082E0LogH2_exact hBridge32
theorem q11EdgeS002G000082E0LogH0_exact : hsum (q11EdgeS002G000082E0LogY ^ 2) 0 6 = q11EdgeS002G000082E0LogH0 := by
  have hBridge1 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt2 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge6 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge8 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082E0LogH0 = N3.frac (217389832399808245335304611218151697103360444339653551152762608389365061458927262819306691193859628750424847314710151692) (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082E0LogH1 = N3.frac (978915657952529600007239636797972819972301332422267573454032200698998582532597815280704253226401) (2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155) := rfl
  have hInt19 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5903133334079085379521 : Int) * (978915657952529600007239636797972819972301332422267573454032200698998582532597815280704253226401 : Int) * (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 : Int) = (1926223217237179195917549388842241749409411609928484912102060004644553504802321149794443794597291580321834270607311307 : Int) * 223657074636802332196801 * 2890097836598238586432878766064504869227239201920586756170937020480827914228437377167531152417155 := rfl
  have hBridge23 : ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH1) = N3.frac (1926223217237179195917549388842241749409411609928484912102060004644553504802321149794443794597291580321834270607311307) (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 + (1926223217237179195917549388842241749409411609928484912102060004644553504802321149794443794597291580321834270607311307 : Int) * 1) * (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 : Int) = (217389832399808245335304611218151697103360444339653551152762608389365061458927262819306691193859628750424847314710151692 : Int) * 1 * 215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH1)) = N3.frac (217389832399808245335304611218151697103360444339653551152762608389365061458927262819306691193859628750424847314710151692) (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217389832399808245335304611218151697103360444339653551152762608389365061458927262819306691193859628750424847314710151692 : Int) * 215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 = (217389832399808245335304611218151697103360444339653551152762608389365061458927262819306691193859628750424847314710151692 : Int) * 215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082E0LogY ^ 2) * q11EdgeS002G000082E0LogH1)) = q11EdgeS002G000082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 0 5 q11EdgeS002G000082E0LogH1 q11EdgeS002G000082E0LogH0 q11EdgeS002G000082E0LogH1_exact hBridge32
theorem q11EdgeS002G000082E0LogP0_exact : (q11EdgeS002G000082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082E0LogP0 := by
  have hBridge1 : q11EdgeS002G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082E0LogP1_exact : (q11EdgeS002G000082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082E0LogP1 := by
  have hBridge1 : q11EdgeS002G000082E0LogP1 = N3.frac (5903133334079085379521) (223657074636802332196801) := rfl
  have hBridge2 : q11EdgeS002G000082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt4 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge8 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge10 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5903133334079085379521 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 1 * 223657074636802332196801 := rfl
  have hBridge15 : (q11EdgeS002G000082E0LogP0 * (q11EdgeS002G000082E0LogY ^ 2)) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5903133334079085379521 : Int) * 223657074636802332196801 = (5903133334079085379521 : Int) * 223657074636802332196801 := rfl
  have hBridge19 : (q11EdgeS002G000082E0LogP0 * (q11EdgeS002G000082E0LogY ^ 2)) = q11EdgeS002G000082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 0 q11EdgeS002G000082E0LogP0 q11EdgeS002G000082E0LogP1 q11EdgeS002G000082E0LogP0_exact hBridge19
theorem q11EdgeS002G000082E0LogP2_exact : (q11EdgeS002G000082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082E0LogP2 := by
  have hBridge1 : q11EdgeS002G000082E0LogP2 = N3.frac (34846983159915658636171166603281980606189441) (50022487035092169076542217931832895518594633601) := rfl
  have hBridge2 : q11EdgeS002G000082E0LogP1 = N3.frac (5903133334079085379521) (223657074636802332196801) := rfl
  have hBridge3 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt4 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge8 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge10 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge9.trans hBridge8
  have hInt11 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50022487035092169076542217931832895518594633601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5903133334079085379521 : Int) * (5903133334079085379521 : Int) * (50022487035092169076542217931832895518594633601 : Int) = (34846983159915658636171166603281980606189441 : Int) * 223657074636802332196801 * 223657074636802332196801 := rfl
  have hBridge15 : (q11EdgeS002G000082E0LogP1 * (q11EdgeS002G000082E0LogY ^ 2)) = N3.frac (34846983159915658636171166603281980606189441) (50022487035092169076542217931832895518594633601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50022487035092169076542217931832895518594633601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50022487035092169076542217931832895518594633601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34846983159915658636171166603281980606189441 : Int) * 50022487035092169076542217931832895518594633601 = (34846983159915658636171166603281980606189441 : Int) * 50022487035092169076542217931832895518594633601 := rfl
  have hBridge19 : (q11EdgeS002G000082E0LogP1 * (q11EdgeS002G000082E0LogY ^ 2)) = q11EdgeS002G000082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 1 q11EdgeS002G000082E0LogP1 q11EdgeS002G000082E0LogP2 q11EdgeS002G000082E0LogP1_exact hBridge19
theorem q11EdgeS002G000082E0LogP3_exact : (q11EdgeS002G000082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082E0LogP3 := by
  have hBridge1 : q11EdgeS002G000082E0LogP3 = N3.frac (205706387883390664012110817403093691487076291766347347583107837761) (11187883116326086262203649073977621710512578275057801184757300019310401) := rfl
  have hBridge2 : q11EdgeS002G000082E0LogP2 = N3.frac (34846983159915658636171166603281980606189441) (50022487035092169076542217931832895518594633601) := rfl
  have hBridge3 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt4 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge8 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge10 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge9.trans hBridge8
  have hInt11 : (50022487035092169076542217931832895518594633601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11187883116326086262203649073977621710512578275057801184757300019310401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34846983159915658636171166603281980606189441 : Int) * (5903133334079085379521 : Int) * (11187883116326086262203649073977621710512578275057801184757300019310401 : Int) = (205706387883390664012110817403093691487076291766347347583107837761 : Int) * 50022487035092169076542217931832895518594633601 * 223657074636802332196801 := rfl
  have hBridge15 : (q11EdgeS002G000082E0LogP2 * (q11EdgeS002G000082E0LogY ^ 2)) = N3.frac (205706387883390664012110817403093691487076291766347347583107837761) (11187883116326086262203649073977621710512578275057801184757300019310401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11187883116326086262203649073977621710512578275057801184757300019310401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11187883116326086262203649073977621710512578275057801184757300019310401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (205706387883390664012110817403093691487076291766347347583107837761 : Int) * 11187883116326086262203649073977621710512578275057801184757300019310401 = (205706387883390664012110817403093691487076291766347347583107837761 : Int) * 11187883116326086262203649073977621710512578275057801184757300019310401 := rfl
  have hBridge19 : (q11EdgeS002G000082E0LogP2 * (q11EdgeS002G000082E0LogY ^ 2)) = q11EdgeS002G000082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 2 q11EdgeS002G000082E0LogP2 q11EdgeS002G000082E0LogP3 q11EdgeS002G000082E0LogP2_exact hBridge19
theorem q11EdgeS002G000082E0LogP4_exact : (q11EdgeS002G000082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082E0LogP4 := by
  have hBridge1 : q11EdgeS002G000082E0LogP4 = N3.frac (1214312235347445501429937532469895665477105284357811082341351119843144810611998379892481) (2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201) := rfl
  have hBridge2 : q11EdgeS002G000082E0LogP3 = N3.frac (205706387883390664012110817403093691487076291766347347583107837761) (11187883116326086262203649073977621710512578275057801184757300019310401) := rfl
  have hBridge3 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt4 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge8 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge10 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge9.trans hBridge8
  have hInt11 : (11187883116326086262203649073977621710512578275057801184757300019310401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205706387883390664012110817403093691487076291766347347583107837761 : Int) * (5903133334079085379521 : Int) * (2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201 : Int) = (1214312235347445501429937532469895665477105284357811082341351119843144810611998379892481 : Int) * 11187883116326086262203649073977621710512578275057801184757300019310401 * 223657074636802332196801 := rfl
  have hBridge15 : (q11EdgeS002G000082E0LogP3 * (q11EdgeS002G000082E0LogY ^ 2)) = N3.frac (1214312235347445501429937532469895665477105284357811082341351119843144810611998379892481) (2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1214312235347445501429937532469895665477105284357811082341351119843144810611998379892481 : Int) * 2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201 = (1214312235347445501429937532469895665477105284357811082341351119843144810611998379892481 : Int) * 2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201 := rfl
  have hBridge19 : (q11EdgeS002G000082E0LogP3 * (q11EdgeS002G000082E0LogY ^ 2)) = q11EdgeS002G000082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 3 q11EdgeS002G000082E0LogP3 q11EdgeS002G000082E0LogP4 q11EdgeS002G000082E0LogP3_exact hBridge19
theorem q11EdgeS002G000082E0LogP5_exact : (q11EdgeS002G000082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082E0LogP5 := by
  have hBridge1 : q11EdgeS002G000082E0LogP5 = N3.frac (7168247034459592955228855512239199212326717177131673112393760676352082517497518038034711487211687995059281601) (559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001) := rfl
  have hBridge2 : q11EdgeS002G000082E0LogP4 = N3.frac (1214312235347445501429937532469895665477105284357811082341351119843144810611998379892481) (2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201) := rfl
  have hBridge3 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt4 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge8 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge10 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge9.trans hBridge8
  have hInt11 : (2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1214312235347445501429937532469895665477105284357811082341351119843144810611998379892481 : Int) * (5903133334079085379521 : Int) * (559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001 : Int) = (7168247034459592955228855512239199212326717177131673112393760676352082517497518038034711487211687995059281601 : Int) * 2502249209175964144097730533389181704958648659671503684996482268814569622708603789755438227201 * 223657074636802332196801 := rfl
  have hBridge15 : (q11EdgeS002G000082E0LogP4 * (q11EdgeS002G000082E0LogY ^ 2)) = N3.frac (7168247034459592955228855512239199212326717177131673112393760676352082517497518038034711487211687995059281601) (559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7168247034459592955228855512239199212326717177131673112393760676352082517497518038034711487211687995059281601 : Int) * 559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001 = (7168247034459592955228855512239199212326717177131673112393760676352082517497518038034711487211687995059281601 : Int) * 559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001 := rfl
  have hBridge19 : (q11EdgeS002G000082E0LogP4 * (q11EdgeS002G000082E0LogY ^ 2)) = q11EdgeS002G000082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 4 q11EdgeS002G000082E0LogP4 q11EdgeS002G000082E0LogP5 q11EdgeS002G000082E0LogP4_exact hBridge19
theorem q11EdgeS002G000082E0LogP6_exact : (q11EdgeS002G000082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082E0LogP6 := by
  have hBridge1 : q11EdgeS002G000082E0LogP6 = N3.frac (42315118016031973387303546246972313851348297797356344746364625332475735681239987088303985566445548588979947208112290592308697493121) (125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801) := rfl
  have hBridge2 : q11EdgeS002G000082E0LogP5 = N3.frac (7168247034459592955228855512239199212326717177131673112393760676352082517497518038034711487211687995059281601) (559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001) := rfl
  have hBridge3 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hInt4 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge8 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge10 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge9.trans hBridge8
  have hInt11 : (559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7168247034459592955228855512239199212326717177131673112393760676352082517497518038034711487211687995059281601 : Int) * (5903133334079085379521 : Int) * (125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801 : Int) = (42315118016031973387303546246972313851348297797356344746364625332475735681239987088303985566445548588979947208112290592308697493121 : Int) * 559645738136548223738667693063141442477794890207078094131585839960313007673051796544187655582499577065202631283384001 * 223657074636802332196801 := rfl
  have hBridge15 : (q11EdgeS002G000082E0LogP5 * (q11EdgeS002G000082E0LogY ^ 2)) = N3.frac (42315118016031973387303546246972313851348297797356344746364625332475735681239987088303985566445548588979947208112290592308697493121) (125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42315118016031973387303546246972313851348297797356344746364625332475735681239987088303985566445548588979947208112290592308697493121 : Int) * 125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801 = (42315118016031973387303546246972313851348297797356344746364625332475735681239987088303985566445548588979947208112290592308697493121 : Int) * 125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801 := rfl
  have hBridge19 : (q11EdgeS002G000082E0LogP5 * (q11EdgeS002G000082E0LogY ^ 2)) = q11EdgeS002G000082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0LogY ^ 2) 5 q11EdgeS002G000082E0LogP5 q11EdgeS002G000082E0LogP6 q11EdgeS002G000082E0LogP5_exact hBridge19
def q11EdgeS002G000082E0LogPositive : QI := ⟨((1925920099431 : Rat) / 1099511627776), ((962960049841 : Rat) / 549755813888)⟩
theorem q11EdgeS002G000082E0LogPositive_exact : logPos q11EdgeS002G000082E0LogArgument q11EdgeS002G000082E0LogK = q11EdgeS002G000082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082E0LogArgument q11EdgeS002G000082E0LogK q11EdgeS002G000082E0LogDown q11EdgeS002G000082E0LogUp q11EdgeS002G000082E0LogY q11EdgeS002G000082E0LogH0 q11EdgeS002G000082E0LogP6 q11EdgeS002G000082E0LogPositive
    q11EdgeS002G000082E0LogDown_exact q11EdgeS002G000082E0LogUp_exact q11EdgeS002G000082E0LogY_exact q11EdgeS002G000082E0LogH0_exact q11EdgeS002G000082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082E0LogDown = N3.frac (198046055905) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G000082E0LogUp = N3.frac (792184223621) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082E0LogY = N3.frac (-76831851039) (472923962849) := rfl
  have hBridge7 : q11EdgeS002G000082E0LogH0 = N3.frac (217389832399808245335304611218151697103360444339653551152762608389365061458927262819306691193859628750424847314710151692) (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385) := rfl
  have hBridge8 : q11EdgeS002G000082E0LogP6 = N3.frac (42315118016031973387303546246972313851348297797356344746364625332475735681239987088303985566445548588979947208112290592308697493121) (125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (198046055905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198046055904 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (472923962849 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472923962848 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-76831851039 : Int) * 1 < (0 : Int) * 472923962849 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76831851038 rfl
  have hBridge16 : q11EdgeS002G000082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082E0LogY) = N3.frac (76831851039) (472923962849) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-76831851039) (472923962849))
  have hInt18 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-76831851039 : Int) * (217389832399808245335304611218151697103360444339653551152762608389365061458927262819306691193859628750424847314710151692 : Int) * (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 : Int) = (-16702463220335242997766090496802839524750437445829112363036423461100788113803379473668974871062596067628483576848129528260837807988 : Int) * 472923962849 * 215463609182571066139387061829309455353951032729725066240660548384720507954124941669512247399262337170103013044102840385 := rfl
  have hBridge22 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0) = N3.frac (-16702463220335242997766090496802839524750437445829112363036423461100788113803379473668974871062596067628483576848129528260837807988) (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16702463220335242997766090496802839524750437445829112363036423461100788113803379473668974871062596067628483576848129528260837807988 : Int) * (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 : Int) = (-33404926440670485995532180993605679049500874891658224726072846922201576227606758947337949742125192135256967153696259056521675615976 : Int) * 1 * 101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) = N3.frac (-33404926440670485995532180993605679049500874891658224726072846922201576227606758947337949742125192135256967153696259056521675615976) (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59195291165904738852377063915951783905308084856358387950673626557322010728713430088152270930181227196310012228543421670400728596236024908683591630462049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (76831851039 : Int) * (42315118016031973387303546246972313851348297797356344746364625332475735681239987088303985566445548588979947208112290592308697493121 : Int) * (59195291165904738852377063915951783905308084856358387950673626557322010728713430088152270930181227196310012228543421670400728596236024908683591630462049 : Int) = (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719 : Int) * 472923962849 * 125168728624574299430641841107084484768385149594089283945590865382108437168390649091679160573694127744881951600368781401877101727491586780801 := rfl
  have hBridge32 : ((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) = N3.frac (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719) (59195291165904738852377063915951783905308084856358387950673626557322010728713430088152270930181227196310012228543421670400728596236024908683591630462049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (472923962849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-76831851039 : Int) * (-76831851039 : Int) * (223657074636802332196801 : Int) = (5903133334079085379521 : Int) * 472923962849 * 472923962849 := rfl
  have hBridge37 : (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) = N3.frac (5903133334079085379521) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082E0LogY ^ 2) = (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogY) := pow_two q11EdgeS002G000082E0LogY
  have hBridge39 : (q11EdgeS002G000082E0LogY ^ 2) = N3.frac (5903133334079085379521) (223657074636802332196801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 223657074636802332196801 - (5903133334079085379521 : Int) * 1) * (223657074636802332196801 : Int) = (217753941302723246817280 : Int) * 1 * 223657074636802332196801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2)) = N3.frac (217753941302723246817280) (223657074636802332196801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (59195291165904738852377063915951783905308084856358387950673626557322010728713430088152270930181227196310012228543421670400728596236024908683591630462049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (223657074636802332196801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (57632909573149746322125095144134771591310761653235438335111594269624011327492341640561784195910841226836876273368259242808773789018997754083710567710720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (217753941302723246817280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719 : Int) * 223657074636802332196801 * (57632909573149746322125095144134771591310761653235438335111594269624011327492341640561784195910841226836876273368259242808773789018997754083710567710720 : Int) = (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719 : Int) * 59195291165904738852377063915951783905308084856358387950673626557322010728713430088152270930181227196310012228543421670400728596236024908683591630462049 * (217753941302723246817280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))) = N3.frac (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719) (57632909573149746322125095144134771591310761653235438335111594269624011327492341640561784195910841226836876273368259242808773789018997754083710567710720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (57632909573149746322125095144134771591310761653235438335111594269624011327492341640561784195910841226836876273368259242808773789018997754083710567710720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719 : Int) * (28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360 : Int) = (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719 : Int) * 1 * 57632909573149746322125095144134771591310761653235438335111594269624011327492341640561784195910841226836876273368259242808773789018997754083710567710720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2)))) = N3.frac (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719) (28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G000082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G000082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G000082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((792184223621 : Int) * 274877906944 - (198046055905 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G000082E0LogUp - q11EdgeS002G000082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792184223620 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (198046055905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (792184223620 : Int) = (1 : Int) * 1099511627776 * (198046055905 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082E0LogUp - q11EdgeS002G000082E0LogDown) / q11EdgeS002G000082E0LogDown) = N3.frac (1) (792184223620) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-33404926440670485995532180993605679049500874891658224726072846922201576227606758947337949742125192135256967153696259056521675615976 : Int) * 28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360 - (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719 : Int) * 101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865) * (2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720 : Int) = (-727405439388693340968582984280812964100765160734931594015273376894452776719741432470039237816355193204295614016537113015552410356586832712693998290695891 : Int) * 101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 * 28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) = N3.frac (-727405439388693340968582984280812964100765160734931594015273376894452776719741432470039237816355193204295614016537113015552410356586832712693998290695891) (2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-727405439388693340968582984280812964100765160734931594015273376894452776719741432470039237816355193204295614016537113015552410356586832712693998290695891 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720) * (211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 : Int) = (370654946754577862341283804522790157292508001156987096202896770518854600799973524162554636168859006934178391845070739575555403553414645670140732758214636658948506115997 : Int) * 2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) + ((q11EdgeS002G000082E0LogK : Rat) * L2.lo)) = N3.frac (370654946754577862341283804522790157292508001156987096202896770518854600799973524162554636168859006934178391845070739575555403553414645670140732758214636658948506115997) (211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (443773403713253046680363232609837741253092864729912875180359275876104887221691030632325738308513477446643947304935596169627558175446282706444571371372544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-33404926440670485995532180993605679049500874891658224726072846922201576227606758947337949742125192135256967153696259056521675615976 : Int) * 28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360 + (3251148844105473793154518319123824322583948805672694487554217130323821572942967874778855158191150425893143940851767443173342924895585399202719 : Int) * 101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865) * (443773403713253046680363232609837741253092864729912875180359275876104887221691030632325738308513477446643947304935596169627558175446282706444571371372544 : Int) = (-145481087777603283795268004027003428591139243011400695588335685162220667729974582047364437020082299768571689685798589224876044821578404455754769362695433 : Int) * 101897903904369694141205808684195610843136362348037680284782213277515528462944992910416702124999238413838709134372254084771116856865 * 28816454786574873161062547572067385795655380826617719167555797134812005663746170820280892097955420613418438136684129621404386894509498877041855283855360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) = N3.frac (-145481087777603283795268004027003428591139243011400695588335685162220667729974582047364437020082299768571689685798589224876044821578404455754769362695433) (443773403713253046680363232609837741253092864729912875180359275876104887221691030632325738308513477446643947304935596169627558175446282706444571371372544) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (443773403713253046680363232609837741253092864729912875180359275876104887221691030632325738308513477446643947304935596169627558175446282706444571371372544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792184223620 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-145481087777603283795268004027003428591139243011400695588335685162220667729974582047364437020082299768571689685798589224876044821578404455754769362695433 : Int) * 792184223620 + (1 : Int) * 443773403713253046680363232609837741253092864729912875180359275876104887221691030632325738308513477446643947304935596169627558175446282706444571371372544) * (2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720 : Int) = (-727405438885215470721618621428905131728151556236920190502617769128870739785812582768786947389069472645360557657713943439253918182875098384081818089720109 : Int) * 443773403713253046680363232609837741253092864729912875180359275876104887221691030632325738308513477446643947304935596169627558175446282706444571371372544 * 792184223620 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) + ((q11EdgeS002G000082E0LogUp - q11EdgeS002G000082E0LogDown) / q11EdgeS002G000082E0LogDown)) = N3.frac (-727405438885215470721618621428905131728151556236920190502617769128870739785812582768786947389069472645360557657713943439253918182875098384081818089720109) (2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-727405438885215470721618621428905131728151556236920190502617769128870739785812582768786947389069472645360557657713943439253918182875098384081818089720109 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720) * (211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 : Int) = (370654946802593253715263464929628252773695731277375028945154079549056582350346052128042484806974993378500972414667113299348257040742771458939693784750383828500037771363 : Int) * 2218867018566265233401816163049188706265464323649564375901796379380524436108455153161628691542567387233219736524677980848137790877231413532222856856862720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) + ((q11EdgeS002G000082E0LogUp - q11EdgeS002G000082E0LogDown) / q11EdgeS002G000082E0LogDown)) + ((q11EdgeS002G000082E0LogK : Rat) * L2.hi)) = N3.frac (370654946802593253715263464929628252773695731277375028945154079549056582350346052128042484806974993378500972414667113299348257040742771458939693784750383828500037771363) (211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1925920099431 : Int) * 211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 ≤ (370654946754577862341283804522790157292508001156987096202896770518854600799973524162554636168859006934178391845070739575555403553414645670140732758214636658948506115997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121932387847952278177208922423069355978882081123581026348259280839756573809737462164455903463030589391266124282561803715187952134648668553630291636874116163352943132672 rfl
  have hInt115 : (370654946754577862341283804522790157292508001156987096202896770518854600799973524162554636168859006934178391845070739575555403553414645670140732758214636658948506115997 : Int) * 1099511627776 < ((1925920099431 : Int)+1) * 211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89675260864803424165951340929247377025255370396343554788615526458953718635298010053259235119443869993005472294574997131687981596166400028162812235125883836647056867327 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) + ((q11EdgeS002G000082E0LogK : Rat) * L2.lo))) = N3.frac (1925920099431) 1099511627776 := root129_rdn_cert (1925920099431 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1925920099682 : Int)-1) * 211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 < (370654946802593253715263464929628252773695731277375028945154079549056582350346052128042484806974993378500972414667113299348257040742771458939693784750383828500037771363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13501337565112277425395848152317235450839575169377054560402136673001825076495413778884271129486699033185108352676550484230294500511149409257624282863350468815448178687 rfl
  have hInt119 : (370654946802593253715263464929628252773695731277375028945154079549056582350346052128042484806974993378500972414667113299348257040742771458939693784750383828500037771363 : Int) * 1099511627776 ≤ (1925920099682 : Int) * 211607648712755702343160263352316733004137451519924581136874807298710292445035472217715138582474459384271596577136800846875933730815068581793103872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198106311147643424917764415199999497553297876350547526576472670625708467368540058438830867452987760351086488224460250362645639230303919172535479589136649531184551821312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) + ((q11EdgeS002G000082E0LogUp - q11EdgeS002G000082E0LogDown) / q11EdgeS002G000082E0LogDown)) + ((q11EdgeS002G000082E0LogK : Rat) * L2.hi))) = N3.frac (1925920099682) 1099511627776 := root129_rup_cert (1925920099682 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082E0LogPositive.lo = N3.frac (1925920099431) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G000082E0LogPositive.hi = N3.frac (962960049841) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1925920099431 : Int) * 1099511627776 = (1925920099431 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) + ((q11EdgeS002G000082E0LogK : Rat) * L2.lo))) = q11EdgeS002G000082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1925920099682 : Int) * 549755813888 = (962960049841 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082E0LogY * q11EdgeS002G000082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082E0LogY) * q11EdgeS002G000082E0LogP6) / ((1 : Rat) - (q11EdgeS002G000082E0LogY ^ 2))))) + ((q11EdgeS002G000082E0LogUp - q11EdgeS002G000082E0LogDown) / q11EdgeS002G000082E0LogDown)) + ((q11EdgeS002G000082E0LogK : Rat) * L2.hi))) = q11EdgeS002G000082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082E0LogValue : QI := ⟨((1925920099431 : Rat) / 1099511627776), ((962960049841 : Rat) / 549755813888)⟩
theorem q11EdgeS002G000082E0LogValue_exact : logI q11EdgeS002G000082E0LogArgument = q11EdgeS002G000082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082E0LogArgument q11EdgeS002G000082E0LogK q11EdgeS002G000082E0LogPositive q11EdgeS002G000082E0LogValue q11EdgeS002G000082E0LogK_exact q11EdgeS002G000082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082E0LogArgument = N3.frac (35449467841978211084322738580749446385761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (35449467841978211084322738580749446385761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35449467841978211084322738580749446385760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082E0LogPositive.lo = N3.frac (1925920099431) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082E0LogPositive.hi = N3.frac (962960049841) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G000082E0LogValue.lo = N3.frac (1925920099431) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082E0LogValue.hi = N3.frac (962960049841) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1925920099431 : Int) * 1099511627776 = (1925920099431 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082E0LogPositive.lo = q11EdgeS002G000082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (962960049841 : Int) * 549755813888 = (962960049841 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G000082E0LogPositive.hi = q11EdgeS002G000082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082E0AtanMagnitude : Rat := ((187955152701643381681 : Rat) / 11060217668750000000)
def q11EdgeS002G000082E0AtanReduced : Rat := ((11060217668750000000 : Rat) / 187955152701643381681)
def q11EdgeS002G000082E0AtanRatio : Rat := ((11060217668750000000 : Rat) / 187955152701643381681)
def q11EdgeS002G000082E0AtanDown : Rat := ((32350371239 : Rat) / 549755813888)
def q11EdgeS002G000082E0AtanUp : Rat := ((64700742479 : Rat) / 1099511627776)
def q11EdgeS002G000082E0AtanIndex : Nat := 0
theorem q11EdgeS002G000082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082E0AtanArgument = q11EdgeS002G000082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082E0AtanArgument = N3.frac (187955152701643381681) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (187955152701643381681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187955152701643381681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082E0AtanMagnitude = N3.frac (187955152701643381681) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187955152701643381681 : Int) * 11060217668750000000 = (187955152701643381681 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082E0AtanArgument = q11EdgeS002G000082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082E0AtanMagnitude = q11EdgeS002G000082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G000082E0AtanMagnitude = N3.frac (187955152701643381681) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (187955152701643381681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176894935032893381680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (187955152701643381681 : Int) = (11060217668750000000 : Int) * 1 * (187955152701643381681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082E0AtanMagnitude) = N3.frac (11060217668750000000) (187955152701643381681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082E0AtanReduced = N3.frac (11060217668750000000) (187955152701643381681) := rfl
  have hInt14 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 187955152701643381681 = (11060217668750000000 : Int) * 187955152701643381681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082E0AtanMagnitude) = q11EdgeS002G000082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082E0AtanIndex_exact : atIdx q11EdgeS002G000082E0AtanReduced = q11EdgeS002G000082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G000082E0AtanReduced = N3.frac (11060217668750000000) (187955152701643381681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187955152701643381681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187955152701643381680 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 187955152701643381681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99473411351643381680 rfl
  have hBridge13 : q11EdgeS002G000082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082E0AtanIndex]
theorem q11EdgeS002G000082E0AtanRatio_exact : (q11EdgeS002G000082E0AtanReduced - (q11EdgeS002G000082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082E0AtanReduced * ((q11EdgeS002G000082E0AtanIndex : Rat) / 4)) = q11EdgeS002G000082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G000082E0AtanReduced = N3.frac (11060217668750000000) (187955152701643381681) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 187955152701643381681) * (187955152701643381681 : Int) = (11060217668750000000 : Int) * 187955152701643381681 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082E0AtanReduced - ((q11EdgeS002G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (187955152701643381681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187955152701643381681 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082E0AtanReduced * ((q11EdgeS002G000082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082E0AtanReduced * ((q11EdgeS002G000082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (187955152701643381681 : Int) = (11060217668750000000 : Int) * 187955152701643381681 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082E0AtanReduced - ((q11EdgeS002G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082E0AtanReduced * ((q11EdgeS002G000082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (187955152701643381681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082E0AtanRatio = N3.frac (11060217668750000000) (187955152701643381681) := rfl
  have hInt35 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187955152701643381681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 187955152701643381681 = (11060217668750000000 : Int) * 187955152701643381681 := rfl
  have hBridge38 : ((q11EdgeS002G000082E0AtanReduced - ((q11EdgeS002G000082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082E0AtanReduced * ((q11EdgeS002G000082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082E0AtanDown_exact : rdn q11EdgeS002G000082E0AtanRatio = q11EdgeS002G000082E0AtanDown := by
  have hBridge1 : q11EdgeS002G000082E0AtanRatio = N3.frac (11060217668750000000) (187955152701643381681) := rfl
  have hInt2 : 0 < (187955152701643381681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64700742478 : Int) * 187955152701643381681 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161994061664556254482 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((64700742478 : Int)+1) * 187955152701643381681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25961091037087127198 rfl
  have hBridge5 : (rdn q11EdgeS002G000082E0AtanRatio) = N3.frac (64700742478) 1099511627776 := root129_rdn_cert (64700742478 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64700742478 : Int) * 549755813888 = (32350371239 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082E0AtanRatio) = q11EdgeS002G000082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082E0AtanUp_exact : rup q11EdgeS002G000082E0AtanRatio = q11EdgeS002G000082E0AtanUp := by
  have hBridge1 : q11EdgeS002G000082E0AtanRatio = N3.frac (11060217668750000000) (187955152701643381681) := rfl
  have hInt2 : 0 < (187955152701643381681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64700742479 : Int)-1) * 187955152701643381681 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161994061664556254481 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (64700742479 : Int) * 187955152701643381681 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25961091037087127199 rfl
  have hBridge5 : (rup q11EdgeS002G000082E0AtanRatio) = N3.frac (64700742479) 1099511627776 := root129_rup_cert (64700742479 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082E0AtanUp = N3.frac (64700742479) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64700742479 : Int) * 1099511627776 = (64700742479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082E0AtanRatio) = q11EdgeS002G000082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082E0AtanH0 : Rat := ((8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G000082E0AtanH1 : Rat := ((9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G000082E0AtanH2 : Rat := ((19084448138266381013115769073041391894753868231240905976348393530281756117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G000082E0AtanH3 : Rat := ((9018755338000076036091904134784634874117654581599 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G000082E0AtanH4 : Rat := ((3315127085266520164885895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G000082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082E0AtanP1 : Rat := ((1046546519301118395121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G000082E0AtanP2 : Rat := ((1095259617061286177532170555478246676604641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G000082E0AtanP3 : Rat := ((1146240139966564876889444629428643325637166511680820395340356561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G000082E0AtanP4 : Rat := ((1199593628765235239666314251100068140696705715227127198554828516774894073212222738881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G000082E0AtanP5 : Rat := ((1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G000082E0AtanP6 : Rat := ((1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G000082E0AtanH6_exact : hsum (-q11EdgeS002G000082E0AtanDown ^ 2) 6 0 = q11EdgeS002G000082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge8 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (-1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082E0AtanH5_exact : hsum (-q11EdgeS002G000082E0AtanDown ^ 2) 5 1 = q11EdgeS002G000082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge8 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (-1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1046546519301118395121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH6)) = q11EdgeS002G000082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082E0AtanDown ^ 2) 5 0 q11EdgeS002G000082E0AtanH6 q11EdgeS002G000082E0AtanH5 q11EdgeS002G000082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c62343bf814ec4e : q11EdgeS002G000082E0AtanH4 = N3.frac (3315127085266520164885895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanH4_exact : hsum (-q11EdgeS002G000082E0AtanDown ^ 2) 4 2 = q11EdgeS002G000082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge8 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (-1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082E0AtanH4 = N3.frac (3315127085266520164885895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c62343bf814ec4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1046546519301118395121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1046546519301118395121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH5) = N3.frac (-1046546519301118395121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1046546519301118395121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315127085266520164885895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH5)) = N3.frac (3315127085266520164885895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3315127085266520164885895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315127085266520164885895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH5)) = q11EdgeS002G000082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082E0AtanDown ^ 2) 4 1 q11EdgeS002G000082E0AtanH5 q11EdgeS002G000082E0AtanH4 q11EdgeS002G000082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd2ea7384c9acb05 : q11EdgeS002G000082E0AtanH3 = N3.frac (9018755338000076036091904134784634874117654581599) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanH3_exact : hsum (-q11EdgeS002G000082E0AtanDown ^ 2) 3 3 = q11EdgeS002G000082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge8 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (-1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082E0AtanH3 = N3.frac (9018755338000076036091904134784634874117654581599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dd2ea7384c9acb05
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082E0AtanH4 = N3.frac (3315127085266520164885895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7c62343bf814ec4e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1046546519301118395121 : Int) * (3315127085266520164885895 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3469434712126538613342252521052330000489718295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH4) = N3.frac (-3469434712126538613342252521052330000489718295) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3469434712126538613342252521052330000489718295 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9018755338000076036091904134784634874117654581599 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH4)) = N3.frac (9018755338000076036091904134784634874117654581599) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9018755338000076036091904134784634874117654581599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9018755338000076036091904134784634874117654581599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH4)) = q11EdgeS002G000082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082E0AtanDown ^ 2) 3 2 q11EdgeS002G000082E0AtanH4 q11EdgeS002G000082E0AtanH3 q11EdgeS002G000082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d81eef7b9ab2c4fb : q11EdgeS002G000082E0AtanH2 = N3.frac (19084448138266381013115769073041391894753868231240905976348393530281756117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanH2_exact : hsum (-q11EdgeS002G000082E0AtanDown ^ 2) 2 4 = q11EdgeS002G000082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge8 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (-1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082E0AtanH2 = N3.frac (19084448138266381013115769073041391894753868231240905976348393530281756117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d81eef7b9ab2c4fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082E0AtanH3 = N3.frac (9018755338000076036091904134784634874117654581599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dd2ea7384c9acb05
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1046546519301118395121 : Int) * (9018755338000076036091904134784634874117654581599 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-9438547007412361130674835438104531888121167923081110912424723617978479 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH3) = N3.frac (-9438547007412361130674835438104531888121167923081110912424723617978479) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-9438547007412361130674835438104531888121167923081110912424723617978479 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19084448138266381013115769073041391894753868231240905976348393530281756117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH3)) = N3.frac (19084448138266381013115769073041391894753868231240905976348393530281756117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19084448138266381013115769073041391894753868231240905976348393530281756117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19084448138266381013115769073041391894753868231240905976348393530281756117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH3)) = q11EdgeS002G000082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082E0AtanDown ^ 2) 2 3 q11EdgeS002G000082E0AtanH3 q11EdgeS002G000082E0AtanH2 q11EdgeS002G000082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_75c9d799dbb1b464 : q11EdgeS002G000082E0AtanH1 = N3.frac (9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanH1_exact : hsum (-q11EdgeS002G000082E0AtanDown ^ 2) 1 5 = q11EdgeS002G000082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge8 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (-1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082E0AtanH1 = N3.frac (9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_75c9d799dbb1b464
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082E0AtanH2 = N3.frac (19084448138266381013115769073041391894753868231240905976348393530281756117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d81eef7b9ab2c4fb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1046546519301118395121 : Int) * (19084448138266381013115769073041391894753868231240905976348393530281756117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-19972762771885390139168730425257451865421344912942159341051676102282578797258288639896564705157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH2) = N3.frac (-19972762771885390139168730425257451865421344912942159341051676102282578797258288639896564705157) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-19972762771885390139168730425257451865421344912942159341051676102282578797258288639896564705157 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH2)) = N3.frac (9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH2)) = q11EdgeS002G000082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082E0AtanDown ^ 2) 1 4 q11EdgeS002G000082E0AtanH2 q11EdgeS002G000082E0AtanH1 q11EdgeS002G000082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4581455f9d9a0ce1 : q11EdgeS002G000082E0AtanH0 = N3.frac (8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanH0_exact : hsum (-q11EdgeS002G000082E0AtanDown ^ 2) 0 6 = q11EdgeS002G000082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge8 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (-1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082E0AtanH0 = N3.frac (8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4581455f9d9a0ce1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082E0AtanH1 = N3.frac (9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_75c9d799dbb1b464
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1046546519301118395121 : Int) * (9616999996949408145666495607956901502689749449313362330068452452939372824627116067909014413465723 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-10064637872926269318917583590089983718034003801386876905673701146591301432357905517943144418760733601899892641303937483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH1) = N3.frac (-10064637872926269318917583590089983718034003801386876905673701146591301432357905517943144418760733601899892641303937483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-10064637872926269318917583590089983718034003801386876905673701146591301432357905517943144418760733601899892641303937483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH1)) = N3.frac (8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082E0AtanDown ^ 2)) * q11EdgeS002G000082E0AtanH1)) = q11EdgeS002G000082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082E0AtanDown ^ 2) 0 5 q11EdgeS002G000082E0AtanH1 q11EdgeS002G000082E0AtanH0 q11EdgeS002G000082E0AtanH1_exact hBridge33
theorem q11EdgeS002G000082E0AtanP0_exact : (q11EdgeS002G000082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_19f3d35824fdbdc2 : q11EdgeS002G000082E0AtanP1 = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanP1_exact : (q11EdgeS002G000082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G000082E0AtanP1 = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_19f3d35824fdbdc2
  have hBridge2 : q11EdgeS002G000082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge10 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1046546519301118395121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082E0AtanP0 * (q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1046546519301118395121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1046546519301118395121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082E0AtanP0 * (q11EdgeS002G000082E0AtanDown ^ 2)) = q11EdgeS002G000082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0AtanDown ^ 2) 0 q11EdgeS002G000082E0AtanP0 q11EdgeS002G000082E0AtanP1 q11EdgeS002G000082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5b6a147c44d02c35 : q11EdgeS002G000082E0AtanP2 = N3.frac (1095259617061286177532170555478246676604641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanP2_exact : (q11EdgeS002G000082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G000082E0AtanP2 = N3.frac (1095259617061286177532170555478246676604641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b6a147c44d02c35
  have hBridge2 : q11EdgeS002G000082E0AtanP1 = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_19f3d35824fdbdc2
  have hBridge3 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge10 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1046546519301118395121 : Int) * (1046546519301118395121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1095259617061286177532170555478246676604641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082E0AtanP1 * (q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (1095259617061286177532170555478246676604641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1095259617061286177532170555478246676604641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1095259617061286177532170555478246676604641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082E0AtanP1 * (q11EdgeS002G000082E0AtanDown ^ 2)) = q11EdgeS002G000082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0AtanDown ^ 2) 1 q11EdgeS002G000082E0AtanP1 q11EdgeS002G000082E0AtanP2 q11EdgeS002G000082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e02532d40187ad13 : q11EdgeS002G000082E0AtanP3 = N3.frac (1146240139966564876889444629428643325637166511680820395340356561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanP3_exact : (q11EdgeS002G000082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G000082E0AtanP3 = N3.frac (1146240139966564876889444629428643325637166511680820395340356561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e02532d40187ad13
  have hBridge2 : q11EdgeS002G000082E0AtanP2 = N3.frac (1095259617061286177532170555478246676604641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5b6a147c44d02c35
  have hBridge3 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge10 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1095259617061286177532170555478246676604641 : Int) * (1046546519301118395121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1146240139966564876889444629428643325637166511680820395340356561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082E0AtanP2 * (q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (1146240139966564876889444629428643325637166511680820395340356561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1146240139966564876889444629428643325637166511680820395340356561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1146240139966564876889444629428643325637166511680820395340356561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082E0AtanP2 * (q11EdgeS002G000082E0AtanDown ^ 2)) = q11EdgeS002G000082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0AtanDown ^ 2) 2 q11EdgeS002G000082E0AtanP2 q11EdgeS002G000082E0AtanP3 q11EdgeS002G000082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_072ae7b968a5837a : q11EdgeS002G000082E0AtanP4 = N3.frac (1199593628765235239666314251100068140696705715227127198554828516774894073212222738881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanP4_exact : (q11EdgeS002G000082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G000082E0AtanP4 = N3.frac (1199593628765235239666314251100068140696705715227127198554828516774894073212222738881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_072ae7b968a5837a
  have hBridge2 : q11EdgeS002G000082E0AtanP3 = N3.frac (1146240139966564876889444629428643325637166511680820395340356561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e02532d40187ad13
  have hBridge3 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge10 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1146240139966564876889444629428643325637166511680820395340356561 : Int) * (1046546519301118395121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1199593628765235239666314251100068140696705715227127198554828516774894073212222738881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082E0AtanP3 * (q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (1199593628765235239666314251100068140696705715227127198554828516774894073212222738881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1199593628765235239666314251100068140696705715227127198554828516774894073212222738881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1199593628765235239666314251100068140696705715227127198554828516774894073212222738881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082E0AtanP3 * (q11EdgeS002G000082E0AtanDown ^ 2)) = q11EdgeS002G000082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0AtanDown ^ 2) 3 q11EdgeS002G000082E0AtanP3 q11EdgeS002G000082E0AtanP4 q11EdgeS002G000082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2ad71ffa9c6719ac : q11EdgeS002G000082E0AtanP5 = N3.frac (1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanP5_exact : (q11EdgeS002G000082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G000082E0AtanP5 = N3.frac (1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2ad71ffa9c6719ac
  have hBridge2 : q11EdgeS002G000082E0AtanP4 = N3.frac (1199593628765235239666314251100068140696705715227127198554828516774894073212222738881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_072ae7b968a5837a
  have hBridge3 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge10 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1199593628765235239666314251100068140696705715227127198554828516774894073212222738881 : Int) * (1046546519301118395121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082E0AtanP4 * (q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082E0AtanP4 * (q11EdgeS002G000082E0AtanDown ^ 2)) = q11EdgeS002G000082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0AtanDown ^ 2) 4 q11EdgeS002G000082E0AtanP4 q11EdgeS002G000082E0AtanP5 q11EdgeS002G000082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d804e20655647eb5 : q11EdgeS002G000082E0AtanP6 = N3.frac (1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanP6_exact : (q11EdgeS002G000082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G000082E0AtanP6 = N3.frac (1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d804e20655647eb5
  have hBridge2 : q11EdgeS002G000082E0AtanP5 = N3.frac (1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2ad71ffa9c6719ac
  have hBridge3 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (32350371239 : Int) * (32350371239 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1046546519301118395121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082E0AtanDown ^ 2) = (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanDown) := pow_two q11EdgeS002G000082E0AtanDown
  have hBridge10 : (q11EdgeS002G000082E0AtanDown ^ 2) = N3.frac (1046546519301118395121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1255430536760054916580076197295222580165443128338689715798598608904857172410603785778995693612029767399601 : Int) * (1046546519301118395121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082E0AtanP5 * (q11EdgeS002G000082E0AtanDown ^ 2)) = N3.frac (1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082E0AtanP5 * (q11EdgeS002G000082E0AtanDown ^ 2)) = q11EdgeS002G000082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082E0AtanDown ^ 2) 5 q11EdgeS002G000082E0AtanP5 q11EdgeS002G000082E0AtanP6 q11EdgeS002G000082E0AtanP5_exact hBridge19
def q11EdgeS002G000082E0AtanSeries : QI := ⟨((1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Rat) / (45045 * 2 ^ 507)), ((1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G000082E0AtanShifted : QI := ⟨((1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Rat) / (45045 * 2 ^ 507)), ((1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G000082E0AtanPositive : QI := ⟨((544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221 : Rat) / (859165191650390625 * 2 ^ 507)), ((544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G000082E0AtanValue : QI := ⟨((831241304683 : Rat) / 549755813888), ((207810326171 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_f089e8cf7adb113e : q11EdgeS002G000082E0AtanSeries.lo = N3.frac (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ed46937082518b5 : q11EdgeS002G000082E0AtanSeries.hi = N3.frac (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanSeries_exact : atser q11EdgeS002G000082E0AtanRatio = q11EdgeS002G000082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082E0AtanRatio q11EdgeS002G000082E0AtanDown q11EdgeS002G000082E0AtanUp q11EdgeS002G000082E0AtanH0 q11EdgeS002G000082E0AtanP6 q11EdgeS002G000082E0AtanSeries
    q11EdgeS002G000082E0AtanDown_exact q11EdgeS002G000082E0AtanUp_exact q11EdgeS002G000082E0AtanH0_exact q11EdgeS002G000082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082E0AtanDown = N3.frac (32350371239) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G000082E0AtanUp = N3.frac (64700742479) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082E0AtanH0 = N3.frac (8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4581455f9d9a0ce1
  have hBridge7 : q11EdgeS002G000082E0AtanP6 = N3.frac (1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d804e20655647eb5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (32350371239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32350371239 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (32350371239 : Int) * (8727724256239513440796082349017757813696448976817030576178539844178939958614863519669284540264518158903377930489135578677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (282345119760973421910483511687539632276473123256052643716989833904141920806682131084619533383080605699981069182443072826404042470803 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanH0) = N3.frac (282345119760973421910483511687539632276473123256052643716989833904141920806682131084619533383080605699981069182443072826404042470803) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (32350371239 : Int) * (1313866458470570239610797460574490485015772934435224976559266561380882287952793961833236657282038355648056743717565778615746721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (42504067689993123407434480722423233403533421199507934790177346146230522492632581972582802872017353531851748088200733903621493955546957319 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanP6) = N3.frac (42504067689993123407434480722423233403533421199507934790177346146230522492632581972582802872017353531851748088200733903621493955546957319) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (42504067689993123407434480722423233403533421199507934790177346146230522492632581972582802872017353531851748088200733903621493955546957319 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (42504067689993123407434480722423233403533421199507934790177346146230522492632581972582802872017353531851748088200733903621493955546957319 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanP6) / (13 : Rat)) = N3.frac (42504067689993123407434480722423233403533421199507934790177346146230522492632581972582802872017353531851748088200733903621493955546957319) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((282345119760973421910483511687539632276473123256052643716989833904141920806682131084619533383080605699981069182443072826404042470803 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (42504067689993123407434480722423233403533421199507934790177346146230522492632581972582802872017353531851748088200733903621493955546957319 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanH0) - ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanP6) / (13 : Rat))) = N3.frac (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((282345119760973421910483511687539632276473123256052643716989833904141920806682131084619533383080605699981069182443072826404042470803 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (42504067689993123407434480722423233403533421199507934790177346146230522492632581972582802872017353531851748088200733903621493955546957319 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1109336492293982782626038410868588340646672206869281066447755319977976895152985348631358552166353574115267180219412612716905805348513766810746927303604393151 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanH0) + ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanP6) / (13 : Rat))) = N3.frac (1109336492293982782626038410868588340646672206869281066447755319977976895152985348631358552166353574115267180219412612716905805348513766810746927303604393151) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((64700742479 : Int) * 549755813888 - (32350371239 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G000082E0AtanUp - q11EdgeS002G000082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1109336492293982782626038410868588340646672206869281066447755319977976895152985348631358552166353574115267180219412612716905805348513766810746927303604393151 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanH0) + ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G000082E0AtanUp - q11EdgeS002G000082E0AtanDown)) = N3.frac (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082E0AtanSeries.lo = N3.frac (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f089e8cf7adb113e
  have hBridge52 : q11EdgeS002G000082E0AtanSeries.hi = N3.frac (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ed46937082518b5
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanH0) - ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanP6) / (13 : Rat))) = q11EdgeS002G000082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanH0) + ((q11EdgeS002G000082E0AtanDown * q11EdgeS002G000082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G000082E0AtanUp - q11EdgeS002G000082E0AtanDown)) = q11EdgeS002G000082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e66135364b6e5c9c : q11EdgeS002G000082E0AtanShifted.lo = N3.frac (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10348c48d3dbb0bd : q11EdgeS002G000082E0AtanShifted.hi = N3.frac (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanShifted_exact : atanS q11EdgeS002G000082E0AtanReduced = q11EdgeS002G000082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082E0AtanReduced q11EdgeS002G000082E0AtanRatio q11EdgeS002G000082E0AtanIndex q11EdgeS002G000082E0AtanSeries q11EdgeS002G000082E0AtanShifted
    q11EdgeS002G000082E0AtanIndex_exact q11EdgeS002G000082E0AtanRatio_exact q11EdgeS002G000082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082E0AtanSeries.lo = N3.frac (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f089e8cf7adb113e
  have hBridge5 : q11EdgeS002G000082E0AtanSeries.hi = N3.frac (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2ed46937082518b5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082E0AtanSeries.lo) = N3.frac (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082E0AtanSeries.hi) = N3.frac (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082E0AtanShifted.lo = N3.frac (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e66135364b6e5c9c
  have hBridge17 : q11EdgeS002G000082E0AtanShifted.hi = N3.frac (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10348c48d3dbb0bd
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082E0AtanSeries.lo) = q11EdgeS002G000082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082E0AtanSeries.hi) = q11EdgeS002G000082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0aa8afdfb3509961 : q11EdgeS002G000082E0AtanPositive.lo = N3.frac (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f51366a1a700e1c : q11EdgeS002G000082E0AtanPositive.hi = N3.frac (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082E0AtanPositive_exact : atanP q11EdgeS002G000082E0AtanMagnitude = q11EdgeS002G000082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082E0AtanMagnitude q11EdgeS002G000082E0AtanReduced q11EdgeS002G000082E0AtanShifted q11EdgeS002G000082E0AtanPositive
    q11EdgeS002G000082E0AtanReduced_exact q11EdgeS002G000082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082E0AtanMagnitude = N3.frac (187955152701643381681) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (187955152701643381681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176894935032893381680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082E0AtanShifted.lo = N3.frac (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e66135364b6e5c9c
  have hBridge24 : q11EdgeS002G000082E0AtanShifted.hi = N3.frac (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10348c48d3dbb0bd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1109336492311148207851744449694587369847848131703563977011273828948979180949655864985745312708140584419526823266396792906403334807537870090101607578460574911 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082E0AtanShifted.hi) = N3.frac (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1109336492293982488072849319216243127125720800476273579961146407387988799223976555253837678222560504116443277139152636984291554117427814713793815363190172481 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082E0AtanShifted.lo) = N3.frac (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082E0AtanPositive.lo = N3.frac (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0aa8afdfb3509961
  have hBridge46 : q11EdgeS002G000082E0AtanPositive.hi = N3.frac (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f51366a1a700e1c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082E0AtanShifted.hi) = q11EdgeS002G000082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082E0AtanShifted.lo) = q11EdgeS002G000082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082E0AtanValue_exact : atanI q11EdgeS002G000082E0AtanArgument = q11EdgeS002G000082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082E0AtanArgument q11EdgeS002G000082E0AtanMagnitude q11EdgeS002G000082E0AtanPositive q11EdgeS002G000082E0AtanValue
    q11EdgeS002G000082E0AtanMagnitude_exact q11EdgeS002G000082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082E0AtanArgument = N3.frac (187955152701643381681) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (187955152701643381681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187955152701643381681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082E0AtanPositive.lo = N3.frac (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0aa8afdfb3509961
  have hBridge10 : q11EdgeS002G000082E0AtanPositive.hi = N3.frac (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f51366a1a700e1c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1662482609366 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 200339575864444024402017379258551931342070469058160588859703455536287665711082983773212884922179427294050663579662999482746002912021584308699176530832465742201263275114496 rfl
  have hInt13 : (544304293062558896303437335853064015484272496607385673848821402534331717994818921095910459525064758786838903694359877928518105716341385117168259059031802245953763909476221 : Int) * 1099511627776 < ((1662482609366 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159645482564954682958197781614492999838590275482879092395850401094304001425266052664084237413807762058639010947988229517767159493030680169052736372642734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G000082E0AtanPositive.lo) = N3.frac (1662482609366) 1099511627776 := root129_rdn_cert (1662482609366 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1662482609368 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200345755071578911614741285030156987106731519881980095226603838936925237925311415358291596218223360906793760600992220478916902634121534105797125407590207210190240871350271 rfl
  have hInt17 : (544304293062886306426752442314307845926021374597330015269749414462469624792776059537463145386182525398146092929377448074845758890350453780792418197916926895941095251337347 : Int) * 1099511627776 ≤ (1662482609368 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159639303357819795745473875842887944073929224659059586028950017693666429211037621079005526117763828445895913926659008521596259770930730371954787495884992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G000082E0AtanPositive.hi) = N3.frac (1662482609368) 1099511627776 := root129_rup_cert (1662482609368 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082E0AtanValue.lo = N3.frac (831241304683) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G000082E0AtanValue.hi = N3.frac (207810326171) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662482609366 : Int) * 549755813888 = (831241304683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082E0AtanPositive.lo) = q11EdgeS002G000082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662482609368 : Int) * 137438953472 = (207810326171 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082E0AtanPositive.hi) = q11EdgeS002G000082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082E0 : EV := ⟨⟨((-92805669113 : Rat) / 1099511627776), ((-92805668811 : Rat) / 1099511627776)⟩, ⟨((1925920099431 : Rat) / 2199023255552), ((962960049841 : Rat) / 1099511627776)⟩, ⟨((831241304683 : Rat) / 549755813888), ((207810326171 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G000082E0AtU_exact : edge q11EdgeS002G000082E0U q11EdgeS002G000082Y = q11EdgeS002G000082E0 := by
  refine q11Edge082_exact q11EdgeS002G000082E0U q11EdgeS002G000082Y q11EdgeS002G000082E0LogArgument q11EdgeS002G000082E0AtanArgument q11EdgeS002G000082E0LogValue q11EdgeS002G000082E0AtanValue q11EdgeS002G000082E0
    q11EdgeS002G000082E0LogArgument_exact q11EdgeS002G000082E0AtanArgument_exact q11EdgeS002G000082E0LogValue_exact q11EdgeS002G000082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082E0U = N3.frac (187955152701643381681) (78423583877207845000) := rfl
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
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (187955152701643381681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187955152701643381681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082E0LogValue.lo = N3.frac (1925920099431) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082E0LogValue.hi = N3.frac (962960049841) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1925920099431 : Int) * (2199023255552 : Int) = (1925920099431 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.lo) = N3.frac (1925920099431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (962960049841 : Int) * (1099511627776 : Int) = (962960049841 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.hi) = N3.frac (962960049841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082E0AtanValue.lo = N3.frac (831241304683) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G000082E0AtanValue.hi = N3.frac (207810326171) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1925920099431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-273103156121 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.lo) - (1 : Rat)) = N3.frac (-273103156121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187955152701643381681 : Int) * (-273103156121 : Int) * (172455284729712933923654205440000 : Int) = (-51331145412023307400492534419401 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.lo) - (1 : Rat))) = N3.frac (-51331145412023307400492534419401) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (831241304683 : Int) * (538922764780352918511419392 : Int) = (114921372063121483971953125 : Int) * 15684716775441569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082E0AtanValue.lo) = N3.frac (114921372063121483971953125) (538922764780352918511419392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51331145412023307400492534419401 : Int) * 538922764780352918511419392 + (114921372063121483971953125 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (-14556306351824432529467534419401 : Int) * 172455284729712933923654205440000 * 538922764780352918511419392 := rfl
  have hBridge57 : ((q11EdgeS002G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082E0AtanValue.lo)) = N3.frac (-14556306351824432529467534419401) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((962960049841 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-136551577935 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.hi) - (1 : Rat)) = N3.frac (-136551577935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17245528472971293392365420544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187955152701643381681 : Int) * (-136551577935 : Int) * (17245528472971293392365420544000 : Int) = (-5133114536484656407238004561747 : Int) * 78423583877207845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.hi) - (1 : Rat))) = N3.frac (-5133114536484656407238004561747) (17245528472971293392365420544000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134730691195088229627854848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (207810326171 : Int) * (134730691195088229627854848 : Int) = (28730343015814934173203125 : Int) * 15684716775441569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082E0AtanValue.hi) = N3.frac (28730343015814934173203125) (134730691195088229627854848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17245528472971293392365420544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134730691195088229627854848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17245528472971293392365420544000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5133114536484656407238004561747 : Int) * 134730691195088229627854848 + (28730343015814934173203125 : Int) * 17245528472971293392365420544000) * (17245528472971293392365420544000 : Int) = (-1455630630460344833068004561747 : Int) * 17245528472971293392365420544000 * 134730691195088229627854848 := rfl
  have hBridge77 : ((q11EdgeS002G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082E0AtanValue.hi)) = N3.frac (-1455630630460344833068004561747) (17245528472971293392365420544000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-92805669113 : Int) * 172455284729712933923654205440000 ≤ (-14556306351824432529467534419401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113330227352751137874663989837824 rfl
  have hInt80 : (-14556306351824432529467534419401 : Int) * 1099511627776 < ((-92805669113 : Int)+1) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59125057376961796048990215602175 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082E0AtanValue.lo))) = N3.frac (-92805669113) 1099511627776 := root129_rdn_cert (-92805669113 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17245528472971293392365420544000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-92805668811 : Int)-1) * 17245528472971293392365420544000 < (-1455630630460344833068004561747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12431072530276500496927401443327 rfl
  have hInt84 : (-1455630630460344833068004561747 : Int) * 1099511627776 ≤ (-92805668811 : Int) * 17245528472971293392365420544000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4814455942694792895438019100672 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082E0AtanValue.hi))) = N3.frac (-92805668811) 1099511627776 := root129_rup_cert (-92805668811 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082E0.g.lo = N3.frac (-92805669113) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-92805669113 : Int) * 1099511627776 = (-92805669113 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082E0AtanValue.lo))) = q11EdgeS002G000082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082E0.g.hi = N3.frac (-92805668811) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-92805668811 : Int) * 1099511627776 = (-92805668811 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082E0AtanValue.hi))) = q11EdgeS002G000082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082E0.l.lo = N3.frac (1925920099431) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1925920099431 : Int) * 2199023255552 = (1925920099431 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.lo) = q11EdgeS002G000082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082E0.l.hi = N3.frac (962960049841) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (962960049841 : Int) * 1099511627776 = (962960049841 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082E0LogValue.hi) = q11EdgeS002G000082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082E0.a.lo = N3.frac (831241304683) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (831241304683 : Int) * 549755813888 = (831241304683 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G000082E0AtanValue.lo = q11EdgeS002G000082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082E0.a.hi = N3.frac (207810326171) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (207810326171 : Int) * 137438953472 = (207810326171 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G000082E0AtanValue.hi = q11EdgeS002G000082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082E0_exact : edge (q11EdgeS002G000082X) q11EdgeS002G000082Y = q11EdgeS002G000082E0 := by
  rw [q11EdgeS002G000082E0U_exact]
  exact q11EdgeS002G000082E0AtU_exact

end Li2Lean.P0.Q11Data
end
