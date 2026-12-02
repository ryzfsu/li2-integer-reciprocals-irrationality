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
def q11EdgeS002G000082F04U : Rat := ((540861280149078684181 : Rat) / 78423583877207845000)
def q11EdgeS002G000082F04LogArgument : Rat := ((292653252779380305600653839937138339640761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082F04AtanArgument : Rat := ((540861280149078684181 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082F04U_exact : q11EdgeS002G000082X + frequencyEdge 4 = q11EdgeS002G000082F04U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 2 + (9 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (540861280149078684181 : Int) * 78423583877207845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G000082X + frequencyEdge 4) = N3.frac (540861280149078684181) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082F04U = N3.frac (540861280149078684181) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (540861280149078684181 : Int) * 78423583877207845000 = (540861280149078684181 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X + frequencyEdge 4) = q11EdgeS002G000082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082F04LogArgument_exact : q11EdgeS002G000082F04U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082F04LogArgument := by
  have hBridge1 : q11EdgeS002G000082F04U = N3.frac (540861280149078684181) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (540861280149078684181 : Int) * (540861280149078684181 : Int) * (6150258508145454250710873329544025000000 : Int) = (292530924364500175915927277437138339640761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082F04U * q11EdgeS002G000082F04U) = N3.frac (292530924364500175915927277437138339640761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04U ^ 2) = (q11EdgeS002G000082F04U * q11EdgeS002G000082F04U) := pow_two q11EdgeS002G000082F04U
  have hBridge8 : (q11EdgeS002G000082F04U ^ 2) = N3.frac (292530924364500175915927277437138339640761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((292530924364500175915927277437138339640761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (292653252779380305600653839937138339640761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082F04U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (292653252779380305600653839937138339640761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082F04LogArgument = N3.frac (292653252779380305600653839937138339640761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292653252779380305600653839937138339640761 : Int) * 6150258508145454250710873329544025000000 = (292653252779380305600653839937138339640761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082F04U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082F04AtanArgument_exact : q11EdgeS002G000082F04U / q11EdgeS002G000082Y = q11EdgeS002G000082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G000082F04U = N3.frac (540861280149078684181) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (540861280149078684181 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (540861280149078684181 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082F04U / q11EdgeS002G000082Y) = N3.frac (540861280149078684181) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082F04AtanArgument = N3.frac (540861280149078684181) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (540861280149078684181 : Int) * 11060217668750000000 = (540861280149078684181 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082F04U / q11EdgeS002G000082Y) = q11EdgeS002G000082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082F04LogK : Int := 6
def q11EdgeS002G000082F04LogDown : Rat := ((408742542477 : Rat) / 549755813888)
def q11EdgeS002G000082F04LogUp : Rat := ((817485084955 : Rat) / 1099511627776)
def q11EdgeS002G000082F04LogY : Rat := ((-141013271411 : Rat) / 958498356365)
theorem q11EdgeS002G000082F04LogK_exact : logRed q11EdgeS002G000082F04LogArgument = q11EdgeS002G000082F04LogK := by
  have hBridge1 : q11EdgeS002G000082F04LogArgument = N3.frac (292653252779380305600653839937138339640761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-603931597696155321875356598982057079159 : Int) * 292653252779380305600653839937138339640761 + (28737417506589135470444205307948100566920 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082F04LogArgument.num = (292653252779380305600653839937138339640761 : Int) ∧ q11EdgeS002G000082F04LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (-603931597696155321875356598982057079159) (28737417506589135470444205307948100566920) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 292653252779380305600653839937138339640761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (292653252779380305600653839937138339640761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 292653252779380305600653839937138339640761 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6150258508145454250710873329544025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6150258508145454250710873329544025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6150258508145454250710873329544025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196808272260654536022747946545408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292653252779380305600653839937138339640761 : Int) * 1 * (196808272260654536022747946545408800000000 : Int) = (292653252779380305600653839937138339640761 : Int) * 6150258508145454250710873329544025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082F04LogArgument / pow2z (5 : Int)) = N3.frac (292653252779380305600653839937138339640761) (196808272260654536022747946545408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196808272260654536022747946545408800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196808272260654536022747946545408799999999 rfl
  have hInt41 : (4 : Int) * 196808272260654536022747946545408800000000 < (292653252779380305600653839937138339640761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90726669295522772710969733629779818922282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G000082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G000082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 292653252779380305600653839937138339640761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G000082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G000082F04LogDown_exact : rdn (q11EdgeS002G000082F04LogArgument / pow2z q11EdgeS002G000082F04LogK) = q11EdgeS002G000082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogArgument = N3.frac (292653252779380305600653839937138339640761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393616544521309072045495893090817600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292653252779380305600653839937138339640761 : Int) * 1 * (393616544521309072045495893090817600000000 : Int) = (292653252779380305600653839937138339640761 : Int) * 6150258508145454250710873329544025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F04LogArgument / pow2z q11EdgeS002G000082F04LogK) = N3.frac (292653252779380305600653839937138339640761) (393616544521309072045495893090817600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (393616544521309072045495893090817600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817485084954 : Int) * 393616544521309072045495893090817600000000 ≤ (292653252779380305600653839937138339640761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95365995128116242782805960392683789377536 rfl
  have hInt18 : (292653252779380305600653839937138339640761 : Int) * 1099511627776 < ((817485084954 : Int)+1) * 393616544521309072045495893090817600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298250549393192829262689932698133810622463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082F04LogArgument / pow2z q11EdgeS002G000082F04LogK)) = N3.frac (817485084954) 1099511627776 := root129_rdn_cert (817485084954 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F04LogDown = N3.frac (408742542477) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817485084954 : Int) * 549755813888 = (408742542477 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082F04LogArgument / pow2z q11EdgeS002G000082F04LogK)) = q11EdgeS002G000082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F04LogUp_exact : rup (q11EdgeS002G000082F04LogArgument / pow2z q11EdgeS002G000082F04LogK) = q11EdgeS002G000082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogArgument = N3.frac (292653252779380305600653839937138339640761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393616544521309072045495893090817600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292653252779380305600653839937138339640761 : Int) * 1 * (393616544521309072045495893090817600000000 : Int) = (292653252779380305600653839937138339640761 : Int) * 6150258508145454250710873329544025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F04LogArgument / pow2z q11EdgeS002G000082F04LogK) = N3.frac (292653252779380305600653839937138339640761) (393616544521309072045495893090817600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (393616544521309072045495893090817600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817485084955 : Int)-1) * 393616544521309072045495893090817600000000 < (292653252779380305600653839937138339640761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95365995128116242782805960392683789377535 rfl
  have hInt18 : (292653252779380305600653839937138339640761 : Int) * 1099511627776 ≤ (817485084955 : Int) * 393616544521309072045495893090817600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 298250549393192829262689932698133810622464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082F04LogArgument / pow2z q11EdgeS002G000082F04LogK)) = N3.frac (817485084955) 1099511627776 := root129_rup_cert (817485084955 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F04LogUp = N3.frac (817485084955) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817485084955 : Int) * 1099511627776 = (817485084955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082F04LogArgument / pow2z q11EdgeS002G000082F04LogK)) = q11EdgeS002G000082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F04LogY_exact : logCoordinate q11EdgeS002G000082F04LogDown = q11EdgeS002G000082F04LogY := by
  have hBridge1 : q11EdgeS002G000082F04LogDown = N3.frac (408742542477) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408742542477 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141013271411 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082F04LogDown - (1 : Rat)) = N3.frac (-141013271411) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408742542477 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958498356365 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082F04LogDown + (1 : Rat)) = N3.frac (958498356365) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141013271411 : Int) * 549755813888 * (958498356365 : Int) = (-141013271411 : Int) * 549755813888 * (958498356365 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082F04LogDown - (1 : Rat)) / (q11EdgeS002G000082F04LogDown + (1 : Rat))) = N3.frac (-141013271411) (958498356365) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082F04LogDown = ((q11EdgeS002G000082F04LogDown - (1 : Rat)) / (q11EdgeS002G000082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082F04LogDown = N3.frac (-141013271411) (958498356365) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt23 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141013271411 : Int) * 958498356365 = (-141013271411 : Int) * 958498356365 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082F04LogDown = q11EdgeS002G000082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082F04LogH0 : Rat := ((456888293388795372213619501669485852100066519231125877716329734099861810359858463283367158537564942897123735290914050436188 : Rat) / 453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125)
def q11EdgeS002G000082F04LogH1 : Rat := ((166737817228963622070090479980339687362170536352181172049408951112133756862173877865189424459259303 : Rat) / 493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125)
def q11EdgeS002G000082F04LogH2 : Rat := ((109166037115391289504477294293635881822144097271492461379386483834955526368 : Rat) / 537379963536020601888872751328035465885000111417895247980278361266110578125)
def q11EdgeS002G000082F04LogH3 : Rat := ((84992017874816725214564790759834924322265762508383 : Rat) / 584923034723701397942574713186782270772020806133125)
def q11EdgeS002G000082F04LogH4 : Rat := ((10284872775124763045523764 : Rat) / 90953190816286247065309275)
def q11EdgeS002G000082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F04LogP1 : Rat := ((19884742714032349930921 : Rat) / 918719099154406536013225)
def q11EdgeS002G000082F04LogP2 : Rat := ((395402992803262625902360562637218593471908241 : Rat) / 844044783151084268315403626532153348877374900625)
def q11EdgeS002G000082F04LogP3 : Rat := ((7862486780251262195343614079392735481258004073983699087150400619961 : Rat) / 775440062822540551066194446360801538073593234369257212092753768060765625)
def q11EdgeS002G000082F04LogP4 : Rat := ((156343526717776955932370978830674939128801218066777599499954088988699943932947213923714081 : Rat) / 712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625)
def q11EdgeS002G000082F04LogP5 : Rat := ((3108850803787437361042578500435409597856741016144303636441123026861452557374336546552000339410327393884104998601 : Rat) / 654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625)
def q11EdgeS002G000082F04LogP6 : Rat := ((61818698369625859778469019204103398779616306205473404068852781566767414455908636032302589147634197613605857676408359697698653151641521 : Rat) / 601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625)
theorem q11EdgeS002G000082F04LogH6_exact : hsum (q11EdgeS002G000082F04LogY ^ 2) 6 0 = q11EdgeS002G000082F04LogH6 := by
  have hBridge1 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt2 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge6 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge8 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082F04LogH5_exact : hsum (q11EdgeS002G000082F04LogY ^ 2) 5 1 = q11EdgeS002G000082F04LogH5 := by
  have hBridge1 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt2 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge6 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge8 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19884742714032349930921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 918719099154406536013225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH6)) = q11EdgeS002G000082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 5 0 q11EdgeS002G000082F04LogH6 q11EdgeS002G000082F04LogH5 q11EdgeS002G000082F04LogH6_exact hBridge32
theorem q11EdgeS002G000082F04LogH4_exact : hsum (q11EdgeS002G000082F04LogY ^ 2) 4 2 = q11EdgeS002G000082F04LogH4 := by
  have hBridge1 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt2 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge6 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge8 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogH4 = N3.frac (10284872775124763045523764) (90953190816286247065309275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10105910090698471896145475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19884742714032349930921 : Int) * (1 : Int) * (10105910090698471896145475 : Int) = (19884742714032349930921 : Int) * 918719099154406536013225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH5) = N3.frac (19884742714032349930921) (10105910090698471896145475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10105910090698471896145475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90953190816286247065309275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10105910090698471896145475 + (19884742714032349930921 : Int) * 9) * (90953190816286247065309275 : Int) = (10284872775124763045523764 : Int) * 9 * 10105910090698471896145475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH5)) = N3.frac (10284872775124763045523764) (90953190816286247065309275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90953190816286247065309275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90953190816286247065309275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10284872775124763045523764 : Int) * 90953190816286247065309275 = (10284872775124763045523764 : Int) * 90953190816286247065309275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH5)) = q11EdgeS002G000082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 4 1 q11EdgeS002G000082F04LogH5 q11EdgeS002G000082F04LogH4 q11EdgeS002G000082F04LogH5_exact hBridge32
theorem q11EdgeS002G000082F04LogH3_exact : hsum (q11EdgeS002G000082F04LogY ^ 2) 3 3 = q11EdgeS002G000082F04LogH3 := by
  have hBridge1 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt2 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge6 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge8 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogH3 = N3.frac (84992017874816725214564790759834924322265762508383) (584923034723701397942574713186782270772020806133125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F04LogH4 = N3.frac (10284872775124763045523764) (90953190816286247065309275) := rfl
  have hInt19 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90953190816286247065309275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83560433531957342563224959026683181538860115161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19884742714032349930921 : Int) * (10284872775124763045523764 : Int) * (83560433531957342563224959026683181538860115161875 : Int) = (204512048979911807334261676164534683343663906644 : Int) * 918719099154406536013225 * 90953190816286247065309275 := rfl
  have hBridge23 : ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH4) = N3.frac (204512048979911807334261676164534683343663906644) (83560433531957342563224959026683181538860115161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83560433531957342563224959026683181538860115161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (584923034723701397942574713186782270772020806133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83560433531957342563224959026683181538860115161875 + (204512048979911807334261676164534683343663906644 : Int) * 7) * (584923034723701397942574713186782270772020806133125 : Int) = (84992017874816725214564790759834924322265762508383 : Int) * 7 * 83560433531957342563224959026683181538860115161875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH4)) = N3.frac (84992017874816725214564790759834924322265762508383) (584923034723701397942574713186782270772020806133125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (584923034723701397942574713186782270772020806133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (584923034723701397942574713186782270772020806133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84992017874816725214564790759834924322265762508383 : Int) * 584923034723701397942574713186782270772020806133125 = (84992017874816725214564790759834924322265762508383 : Int) * 584923034723701397942574713186782270772020806133125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH4)) = q11EdgeS002G000082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 3 2 q11EdgeS002G000082F04LogH4 q11EdgeS002G000082F04LogH3 q11EdgeS002G000082F04LogH4_exact hBridge32
theorem q11EdgeS002G000082F04LogH2_exact : hsum (q11EdgeS002G000082F04LogY ^ 2) 2 4 = q11EdgeS002G000082F04LogH2 := by
  have hBridge1 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt2 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge6 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge8 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogH2 = N3.frac (109166037115391289504477294293635881822144097271492461379386483834955526368) (537379963536020601888872751328035465885000111417895247980278361266110578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F04LogH3 = N3.frac (84992017874816725214564790759834924322265762508383) (584923034723701397942574713186782270772020806133125) := rfl
  have hInt19 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (584923034723701397942574713186782270772020806133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (537379963536020601888872751328035465885000111417895247980278361266110578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19884742714032349930921 : Int) * (84992017874816725214564790759834924322265762508383 : Int) * (537379963536020601888872751328035465885000111417895247980278361266110578125 : Int) = (1690044408187169126702744028028788645144074987913411783330811581733410743 : Int) * 918719099154406536013225 * 584923034723701397942574713186782270772020806133125 := rfl
  have hBridge23 : ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH3) = N3.frac (1690044408187169126702744028028788645144074987913411783330811581733410743) (537379963536020601888872751328035465885000111417895247980278361266110578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (537379963536020601888872751328035465885000111417895247980278361266110578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (537379963536020601888872751328035465885000111417895247980278361266110578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 537379963536020601888872751328035465885000111417895247980278361266110578125 + (1690044408187169126702744028028788645144074987913411783330811581733410743 : Int) * 5) * (537379963536020601888872751328035465885000111417895247980278361266110578125 : Int) = (109166037115391289504477294293635881822144097271492461379386483834955526368 : Int) * 5 * 537379963536020601888872751328035465885000111417895247980278361266110578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH3)) = N3.frac (109166037115391289504477294293635881822144097271492461379386483834955526368) (537379963536020601888872751328035465885000111417895247980278361266110578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (537379963536020601888872751328035465885000111417895247980278361266110578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (537379963536020601888872751328035465885000111417895247980278361266110578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (109166037115391289504477294293635881822144097271492461379386483834955526368 : Int) * 537379963536020601888872751328035465885000111417895247980278361266110578125 = (109166037115391289504477294293635881822144097271492461379386483834955526368 : Int) * 537379963536020601888872751328035465885000111417895247980278361266110578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH3)) = q11EdgeS002G000082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 2 3 q11EdgeS002G000082F04LogH3 q11EdgeS002G000082F04LogH2 q11EdgeS002G000082F04LogH3_exact hBridge32
theorem q11EdgeS002G000082F04LogH1_exact : hsum (q11EdgeS002G000082F04LogY ^ 2) 1 5 = q11EdgeS002G000082F04LogH1 := by
  have hBridge1 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt2 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge6 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge8 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogH1 = N3.frac (166737817228963622070090479980339687362170536352181172049408951112133756862173877865189424459259303) (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F04LogH2 = N3.frac (109166037115391289504477294293635881822144097271492461379386483834955526368) (537379963536020601888872751328035465885000111417895247980278361266110578125) := rfl
  have hInt19 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (537379963536020601888872751328035465885000111417895247980278361266110578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19884742714032349930921 : Int) * (109166037115391289504477294293635881822144097271492461379386483834955526368 : Int) * (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 : Int) = (2170738561150062034992821778405164830422456990344290282474522459935406094585544777195111994024928 : Int) * 918719099154406536013225 * 537379963536020601888872751328035465885000111417895247980278361266110578125 := rfl
  have hBridge23 : ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH2) = N3.frac (2170738561150062034992821778405164830422456990344290282474522459935406094585544777195111994024928) (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 + (2170738561150062034992821778405164830422456990344290282474522459935406094585544777195111994024928 : Int) * 3) * (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 : Int) = (166737817228963622070090479980339687362170536352181172049408951112133756862173877865189424459259303 : Int) * 3 * 493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH2)) = N3.frac (166737817228963622070090479980339687362170536352181172049408951112133756862173877865189424459259303) (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (166737817228963622070090479980339687362170536352181172049408951112133756862173877865189424459259303 : Int) * 493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 = (166737817228963622070090479980339687362170536352181172049408951112133756862173877865189424459259303 : Int) * 493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH2)) = q11EdgeS002G000082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 1 4 q11EdgeS002G000082F04LogH2 q11EdgeS002G000082F04LogH1 q11EdgeS002G000082F04LogH2_exact hBridge32
theorem q11EdgeS002G000082F04LogH0_exact : hsum (q11EdgeS002G000082F04LogY ^ 2) 0 6 = q11EdgeS002G000082F04LogH0 := by
  have hBridge1 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt2 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge6 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge8 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F04LogH0 = N3.frac (456888293388795372213619501669485852100066519231125877716329734099861810359858463283367158537564942897123735290914050436188) (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F04LogH1 = N3.frac (166737817228963622070090479980339687362170536352181172049408951112133756862173877865189424459259303) (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125) := rfl
  have hInt19 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19884742714032349930921 : Int) * (166737817228963622070090479980339687362170536352181172049408951112133756862173877865189424459259303 : Int) * (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 : Int) = (3315538596297292010598556565924211839567542174278787652477079668876859114325916113240354816912939383997805128230876608063 : Int) * 918719099154406536013225 * 493701236003440680105292974605803567595244238085510645300803285956595052302764999263982937395703125 := rfl
  have hBridge23 : ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH1) = N3.frac (3315538596297292010598556565924211839567542174278787652477079668876859114325916113240354816912939383997805128230876608063) (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 + (3315538596297292010598556565924211839567542174278787652477079668876859114325916113240354816912939383997805128230876608063 : Int) * 1) * (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 : Int) = (456888293388795372213619501669485852100066519231125877716329734099861810359858463283367158537564942897123735290914050436188 : Int) * 1 * 453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH1)) = N3.frac (456888293388795372213619501669485852100066519231125877716329734099861810359858463283367158537564942897123735290914050436188) (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456888293388795372213619501669485852100066519231125877716329734099861810359858463283367158537564942897123735290914050436188 : Int) * 453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 = (456888293388795372213619501669485852100066519231125877716329734099861810359858463283367158537564942897123735290914050436188 : Int) * 453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F04LogY ^ 2) * q11EdgeS002G000082F04LogH1)) = q11EdgeS002G000082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 0 5 q11EdgeS002G000082F04LogH1 q11EdgeS002G000082F04LogH0 q11EdgeS002G000082F04LogH1_exact hBridge32
theorem q11EdgeS002G000082F04LogP0_exact : (q11EdgeS002G000082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F04LogP0 := by
  have hBridge1 : q11EdgeS002G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082F04LogP1_exact : (q11EdgeS002G000082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F04LogP1 := by
  have hBridge1 : q11EdgeS002G000082F04LogP1 = N3.frac (19884742714032349930921) (918719099154406536013225) := rfl
  have hBridge2 : q11EdgeS002G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt4 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge8 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge10 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19884742714032349930921 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 1 * 918719099154406536013225 := rfl
  have hBridge15 : (q11EdgeS002G000082F04LogP0 * (q11EdgeS002G000082F04LogY ^ 2)) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19884742714032349930921 : Int) * 918719099154406536013225 = (19884742714032349930921 : Int) * 918719099154406536013225 := rfl
  have hBridge19 : (q11EdgeS002G000082F04LogP0 * (q11EdgeS002G000082F04LogY ^ 2)) = q11EdgeS002G000082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 0 q11EdgeS002G000082F04LogP0 q11EdgeS002G000082F04LogP1 q11EdgeS002G000082F04LogP0_exact hBridge19
theorem q11EdgeS002G000082F04LogP2_exact : (q11EdgeS002G000082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F04LogP2 := by
  have hBridge1 : q11EdgeS002G000082F04LogP2 = N3.frac (395402992803262625902360562637218593471908241) (844044783151084268315403626532153348877374900625) := rfl
  have hBridge2 : q11EdgeS002G000082F04LogP1 = N3.frac (19884742714032349930921) (918719099154406536013225) := rfl
  have hBridge3 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt4 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge8 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge10 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge9.trans hBridge8
  have hInt11 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (844044783151084268315403626532153348877374900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19884742714032349930921 : Int) * (19884742714032349930921 : Int) * (844044783151084268315403626532153348877374900625 : Int) = (395402992803262625902360562637218593471908241 : Int) * 918719099154406536013225 * 918719099154406536013225 := rfl
  have hBridge15 : (q11EdgeS002G000082F04LogP1 * (q11EdgeS002G000082F04LogY ^ 2)) = N3.frac (395402992803262625902360562637218593471908241) (844044783151084268315403626532153348877374900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844044783151084268315403626532153348877374900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (844044783151084268315403626532153348877374900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (395402992803262625902360562637218593471908241 : Int) * 844044783151084268315403626532153348877374900625 = (395402992803262625902360562637218593471908241 : Int) * 844044783151084268315403626532153348877374900625 := rfl
  have hBridge19 : (q11EdgeS002G000082F04LogP1 * (q11EdgeS002G000082F04LogY ^ 2)) = q11EdgeS002G000082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 1 q11EdgeS002G000082F04LogP1 q11EdgeS002G000082F04LogP2 q11EdgeS002G000082F04LogP1_exact hBridge19
theorem q11EdgeS002G000082F04LogP3_exact : (q11EdgeS002G000082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F04LogP3 := by
  have hBridge1 : q11EdgeS002G000082F04LogP3 = N3.frac (7862486780251262195343614079392735481258004073983699087150400619961) (775440062822540551066194446360801538073593234369257212092753768060765625) := rfl
  have hBridge2 : q11EdgeS002G000082F04LogP2 = N3.frac (395402992803262625902360562637218593471908241) (844044783151084268315403626532153348877374900625) := rfl
  have hBridge3 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt4 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge8 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge10 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge9.trans hBridge8
  have hInt11 : (844044783151084268315403626532153348877374900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (775440062822540551066194446360801538073593234369257212092753768060765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (395402992803262625902360562637218593471908241 : Int) * (19884742714032349930921 : Int) * (775440062822540551066194446360801538073593234369257212092753768060765625 : Int) = (7862486780251262195343614079392735481258004073983699087150400619961 : Int) * 844044783151084268315403626532153348877374900625 * 918719099154406536013225 := rfl
  have hBridge15 : (q11EdgeS002G000082F04LogP2 * (q11EdgeS002G000082F04LogY ^ 2)) = N3.frac (7862486780251262195343614079392735481258004073983699087150400619961) (775440062822540551066194446360801538073593234369257212092753768060765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775440062822540551066194446360801538073593234369257212092753768060765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (775440062822540551066194446360801538073593234369257212092753768060765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7862486780251262195343614079392735481258004073983699087150400619961 : Int) * 775440062822540551066194446360801538073593234369257212092753768060765625 = (7862486780251262195343614079392735481258004073983699087150400619961 : Int) * 775440062822540551066194446360801538073593234369257212092753768060765625 := rfl
  have hBridge19 : (q11EdgeS002G000082F04LogP2 * (q11EdgeS002G000082F04LogY ^ 2)) = q11EdgeS002G000082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 2 q11EdgeS002G000082F04LogP2 q11EdgeS002G000082F04LogP3 q11EdgeS002G000082F04LogP2_exact hBridge19
theorem q11EdgeS002G000082F04LogP4_exact : (q11EdgeS002G000082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F04LogP4 := by
  have hBridge1 : q11EdgeS002G000082F04LogP4 = N3.frac (156343526717776955932370978830674939128801218066777599499954088988699943932947213923714081) (712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625) := rfl
  have hBridge2 : q11EdgeS002G000082F04LogP3 = N3.frac (7862486780251262195343614079392735481258004073983699087150400619961) (775440062822540551066194446360801538073593234369257212092753768060765625) := rfl
  have hBridge3 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt4 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge8 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge10 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge9.trans hBridge8
  have hInt11 : (775440062822540551066194446360801538073593234369257212092753768060765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7862486780251262195343614079392735481258004073983699087150400619961 : Int) * (19884742714032349930921 : Int) * (712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625 : Int) = (156343526717776955932370978830674939128801218066777599499954088988699943932947213923714081 : Int) * 775440062822540551066194446360801538073593234369257212092753768060765625 * 918719099154406536013225 := rfl
  have hBridge15 : (q11EdgeS002G000082F04LogP3 * (q11EdgeS002G000082F04LogY ^ 2)) = N3.frac (156343526717776955932370978830674939128801218066777599499954088988699943932947213923714081) (712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (156343526717776955932370978830674939128801218066777599499954088988699943932947213923714081 : Int) * 712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625 = (156343526717776955932370978830674939128801218066777599499954088988699943932947213923714081 : Int) * 712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625 := rfl
  have hBridge19 : (q11EdgeS002G000082F04LogP3 * (q11EdgeS002G000082F04LogY ^ 2)) = q11EdgeS002G000082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 3 q11EdgeS002G000082F04LogP3 q11EdgeS002G000082F04LogP4 q11EdgeS002G000082F04LogP3_exact hBridge19
theorem q11EdgeS002G000082F04LogP5_exact : (q11EdgeS002G000082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F04LogP5 := by
  have hBridge1 : q11EdgeS002G000082F04LogP5 = N3.frac (3108850803787437361042578500435409597856741016144303636441123026861452557374336546552000339410327393884104998601) (654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625) := rfl
  have hBridge2 : q11EdgeS002G000082F04LogP4 = N3.frac (156343526717776955932370978830674939128801218066777599499954088988699943932947213923714081) (712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625) := rfl
  have hBridge3 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt4 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge8 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge10 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge9.trans hBridge8
  have hInt11 : (712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156343526717776955932370978830674939128801218066777599499954088988699943932947213923714081 : Int) * (19884742714032349930921 : Int) * (654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625 : Int) = (3108850803787437361042578500435409597856741016144303636441123026861452557374336546552000339410327393884104998601 : Int) * 712411595964560865952803715159889707929645365202757063926123067758434418907308801246728625390625 * 918719099154406536013225 := rfl
  have hBridge15 : (q11EdgeS002G000082F04LogP4 * (q11EdgeS002G000082F04LogY ^ 2)) = N3.frac (3108850803787437361042578500435409597856741016144303636441123026861452557374336546552000339410327393884104998601) (654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3108850803787437361042578500435409597856741016144303636441123026861452557374336546552000339410327393884104998601 : Int) * 654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625 = (3108850803787437361042578500435409597856741016144303636441123026861452557374336546552000339410327393884104998601 : Int) * 654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625 := rfl
  have hBridge19 : (q11EdgeS002G000082F04LogP4 * (q11EdgeS002G000082F04LogY ^ 2)) = q11EdgeS002G000082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 4 q11EdgeS002G000082F04LogP4 q11EdgeS002G000082F04LogP5 q11EdgeS002G000082F04LogP4_exact hBridge19
theorem q11EdgeS002G000082F04LogP6_exact : (q11EdgeS002G000082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F04LogP6 := by
  have hBridge1 : q11EdgeS002G000082F04LogP6 = N3.frac (61818698369625859778469019204103398779616306205473404068852781566767414455908636032302589147634197613605857676408359697698653151641521) (601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625) := rfl
  have hBridge2 : q11EdgeS002G000082F04LogP5 = N3.frac (3108850803787437361042578500435409597856741016144303636441123026861452557374336546552000339410327393884104998601) (654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625) := rfl
  have hBridge3 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hInt4 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge8 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge10 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge9.trans hBridge8
  have hInt11 : (654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3108850803787437361042578500435409597856741016144303636441123026861452557374336546552000339410327393884104998601 : Int) * (19884742714032349930921 : Int) * (601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625 : Int) = (61818698369625859778469019204103398779616306205473404068852781566767414455908636032302589147634197613605857676408359697698653151641521 : Int) * 654506139671714401447360671145110592006492030385060736022875403219314503961807427373920351689252530321971039195791015625 * 918719099154406536013225 := rfl
  have hBridge15 : (q11EdgeS002G000082F04LogP5 * (q11EdgeS002G000082F04LogY ^ 2)) = N3.frac (61818698369625859778469019204103398779616306205473404068852781566767414455908636032302589147634197613605857676408359697698653151641521) (601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61818698369625859778469019204103398779616306205473404068852781566767414455908636032302589147634197613605857676408359697698653151641521 : Int) * 601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625 = (61818698369625859778469019204103398779616306205473404068852781566767414455908636032302589147634197613605857676408359697698653151641521 : Int) * 601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625 := rfl
  have hBridge19 : (q11EdgeS002G000082F04LogP5 * (q11EdgeS002G000082F04LogY ^ 2)) = q11EdgeS002G000082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04LogY ^ 2) 5 q11EdgeS002G000082F04LogP5 q11EdgeS002G000082F04LogP6 q11EdgeS002G000082F04LogP5_exact hBridge19
def q11EdgeS002G000082F04LogPositive : QI := ⟨((4246857456399 : Rat) / 1099511627776), ((4246857456469 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082F04LogPositive_exact : logPos q11EdgeS002G000082F04LogArgument q11EdgeS002G000082F04LogK = q11EdgeS002G000082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082F04LogArgument q11EdgeS002G000082F04LogK q11EdgeS002G000082F04LogDown q11EdgeS002G000082F04LogUp q11EdgeS002G000082F04LogY q11EdgeS002G000082F04LogH0 q11EdgeS002G000082F04LogP6 q11EdgeS002G000082F04LogPositive
    q11EdgeS002G000082F04LogDown_exact q11EdgeS002G000082F04LogUp_exact q11EdgeS002G000082F04LogY_exact q11EdgeS002G000082F04LogH0_exact q11EdgeS002G000082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F04LogDown = N3.frac (408742542477) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G000082F04LogUp = N3.frac (817485084955) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082F04LogY = N3.frac (-141013271411) (958498356365) := rfl
  have hBridge7 : q11EdgeS002G000082F04LogH0 = N3.frac (456888293388795372213619501669485852100066519231125877716329734099861810359858463283367158537564942897123735290914050436188) (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125) := rfl
  have hBridge8 : q11EdgeS002G000082F04LogP6 = N3.frac (61818698369625859778469019204103398779616306205473404068852781566767414455908636032302589147634197613605857676408359697698653151641521) (601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408742542477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408742542476 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958498356365 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958498356364 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141013271411 : Int) * 1 < (0 : Int) * 958498356365 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141013271410 rfl
  have hBridge16 : q11EdgeS002G000082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082F04LogY) = N3.frac (141013271411) (958498356365) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141013271411) (958498356365))
  have hInt18 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141013271411 : Int) * (456888293388795372213619501669485852100066519231125877716329734099861810359858463283367158537564942897123735290914050436188 : Int) * (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 : Int) = (-64427312920142798768299894659601776079011284407492804433518401661393275241868533062522831328821511131790825935827782036431521380221268 : Int) * 958498356365 * 453572754792498080203020945103561640260498977056847090063852654430984951245532547170126803720652003513125930162683173828125 := rfl
  have hBridge22 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0) = N3.frac (-64427312920142798768299894659601776079011284407492804433518401661393275241868533062522831328821511131790825935827782036431521380221268) (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64427312920142798768299894659601776079011284407492804433518401661393275241868533062522831328821511131790825935827782036431521380221268 : Int) * (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 : Int) = (-128854625840285597536599789319203552158022568814985608867036803322786550483737066125045662657643022263581651871655564072863042760442536 : Int) * 1 * 434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) = N3.frac (-128854625840285597536599789319203552158022568814985608867036803322786550483737066125045662657643022263581651871655564072863042760442536) (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (576352050122761980129097520893442272619803355338901116732453870667919356718127940023084715714189620435204093164542917362257885763267355673590354776611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141013271411 : Int) * (61818698369625859778469019204103398779616306205473404068852781566767414455908636032302589147634197613605857676408359697698653151641521 : Int) * (576352050122761980129097520893442272619803355338901116732453870667919356718127940023084715714189620435204093164542917362257885763267355673590354776611328125 : Int) = (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131 : Int) * 958498356365 * 601307291030225636509140933328430071876853985030569433961862765335655356482023778147352437076486734112130741321391684035345305370942461181640625 := rfl
  have hBridge32 : ((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) = N3.frac (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131) (576352050122761980129097520893442272619803355338901116732453870667919356718127940023084715714189620435204093164542917362257885763267355673590354776611328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958498356365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141013271411 : Int) * (-141013271411 : Int) * (918719099154406536013225 : Int) = (19884742714032349930921 : Int) * 958498356365 * 958498356365 := rfl
  have hBridge37 : (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) = N3.frac (19884742714032349930921) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082F04LogY ^ 2) = (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogY) := pow_two q11EdgeS002G000082F04LogY
  have hBridge39 : (q11EdgeS002G000082F04LogY ^ 2) = N3.frac (19884742714032349930921) (918719099154406536013225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 918719099154406536013225 - (19884742714032349930921 : Int) * 1) * (918719099154406536013225 : Int) = (898834356440374186082304 : Int) * 1 * 918719099154406536013225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2)) = N3.frac (898834356440374186082304) (918719099154406536013225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (576352050122761980129097520893442272619803355338901116732453870667919356718127940023084715714189620435204093164542917362257885763267355673590354776611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (918719099154406536013225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (563877494799002409345330802910056475824911219985699273049208028646096115731721279437625824455897609323736179173815035781419563027864466100951449600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (898834356440374186082304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131 : Int) * 918719099154406536013225 * (563877494799002409345330802910056475824911219985699273049208028646096115731721279437625824455897609323736179173815035781419563027864466100951449600000000000 : Int) = (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131 : Int) * 576352050122761980129097520893442272619803355338901116732453870667919356718127940023084715714189620435204093164542917362257885763267355673590354776611328125 * (898834356440374186082304 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))) = N3.frac (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131) (563877494799002409345330802910056475824911219985699273049208028646096115731721279437625824455897609323736179173815035781419563027864466100951449600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (563877494799002409345330802910056475824911219985699273049208028646096115731721279437625824455897609323736179173815035781419563027864466100951449600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131 : Int) * (281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000 : Int) = (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131 : Int) * 1 * 563877494799002409345330802910056475824911219985699273049208028646096115731721279437625824455897609323736179173815035781419563027864466100951449600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2)))) = N3.frac (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131) (281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G000082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G000082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G000082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817485084955 : Int) * 549755813888 - (408742542477 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G000082F04LogUp - q11EdgeS002G000082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817485084954 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408742542477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (817485084954 : Int) = (1 : Int) * 1099511627776 * (408742542477 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082F04LogUp - q11EdgeS002G000082F04LogDown) / q11EdgeS002G000082F04LogDown) = N3.frac (1) (817485084954) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1447285569984106183986349060802478287950605464629961467492967273524980030378084617223239616103470530597589526546125258505643545104852129659108720640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128854625840285597536599789319203552158022568814985608867036803322786550483737066125045662657643022263581651871655564072863042760442536 : Int) * 281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000 - (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131 : Int) * 434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625) * (1447285569984106183986349060802478287950605464629961467492967273524980030378084617223239616103470530597589526546125258505643545104852129659108720640000000000 : Int) = (-428959128531853455358588764723288007253725977108352326905573151904964618431952064125538544509470148279059777779436376154079275286913463031235390632176515113 : Int) * 434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 * 281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) = N3.frac (-428959128531853455358588764723288007253725977108352326905573151904964618431952064125538544509470148279059777779436376154079275286913463031235390632176515113) (1447285569984106183986349060802478287950605464629961467492967273524980030378084617223239616103470530597589526546125258505643545104852129659108720640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1447285569984106183986349060802478287950605464629961467492967273524980030378084617223239616103470530597589526546125258505643545104852129659108720640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (70668240721880184764958450234496010153838157452634837279930042652586915545804912950353496880052272001835426100885022387970876225822857893511168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-428959128531853455358588764723288007253725977108352326905573151904964618431952064125538544509470148279059777779436376154079275286913463031235390632176515113 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 1447285569984106183986349060802478287950605464629961467492967273524980030378084617223239616103470530597589526546125258505643545104852129659108720640000000000) * (70668240721880184764958450234496010153838157452634837279930042652586915545804912950353496880052272001835426100885022387970876225822857893511168000000000000000000000 : Int) = (272955680921172178708137820557057924741341859038002445289608759809405687046765085233656502959482346480225498330884052790187480866170068375813933799705686911828461211 : Int) * 1447285569984106183986349060802478287950605464629961467492967273524980030378084617223239616103470530597589526546125258505643545104852129659108720640000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) + ((q11EdgeS002G000082F04LogK : Rat) * L2.lo)) = N3.frac (272955680921172178708137820557057924741341859038002445289608759809405687046765085233656502959482346480225498330884052790187480866170068375813933799705686911828461211) (70668240721880184764958450234496010153838157452634837279930042652586915545804912950353496880052272001835426100885022387970876225822857893511168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128854625840285597536599789319203552158022568814985608867036803322786550483737066125045662657643022263581651871655564072863042760442536 : Int) * 281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000 + (8717256891470794563465480139083203777017600361393704661703209018476871232581769385441899166753364256632611314902809837720894088961576340949856131 : Int) * 434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625) * (21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000 : Int) = (-6434386926635344269092329108075636167387076274964574447928966760672175087633842792065485682283999752505878571170123499816156414294684255768448102976369882521 : Int) * 434748739960554586507013521389432726897151679943751780995335892171641410096892606011678373394875911973475409764193599172499397509765625 * 281938747399501204672665401455028237912455609992849636524604014323048057865860639718812912227948804661868089586907517890709781513932233050475724800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) = N3.frac (-6434386926635344269092329108075636167387076274964574447928966760672175087633842792065485682283999752505878571170123499816156414294684255768448102976369882521) (21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817485084954 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6434386926635344269092329108075636167387076274964574447928966760672175087633842792065485682283999752505878571170123499816156414294684255768448102976369882521 : Int) * 817485084954 + (1 : Int) * 21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000) * (21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000 : Int) = (-6434386926608788086050796090773301220556890887700355908964915233292026152730202866376518884999813134083813240881707475575837686042120094703429120576369882521 : Int) * 21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000 * 817485084954 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) + ((q11EdgeS002G000082F04LogUp - q11EdgeS002G000082F04LogDown) / q11EdgeS002G000082F04LogDown)) = N3.frac (-6434386926608788086050796090773301220556890887700355908964915233292026152730202866376518884999813134083813240881707475575837686042120094703429120576369882521) (21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (212004722165640554294875350703488030461514472357904511839790127957760746637414738851060490640156816005506278302655067163912628677468573680533504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6434386926608788086050796090773301220556890887700355908964915233292026152730202866376518884999813134083813240881707475575837686042120094703429120576369882521 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000) * (212004722165640554294875350703488030461514472357904511839790127957760746637414738851060490640156816005506278302655067163912628677468573680533504000000000000000000000 : Int) = (818867042776885810972638960512722489505351457821010773764668433110825846841696087245147316352824643988061016391667300113620396706427520791803223840188491749580303407 : Int) * 21709283549761592759795235912037174319259081969449422012394509102874700455671269258348594241552057958963842898191878877584653176572781944886630809600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) + ((q11EdgeS002G000082F04LogUp - q11EdgeS002G000082F04LogDown) / q11EdgeS002G000082F04LogDown)) + ((q11EdgeS002G000082F04LogK : Rat) * L2.hi)) = N3.frac (818867042776885810972638960512722489505351457821010773764668433110825846841696087245147316352824643988061016391667300113620396706427520791803223840188491749580303407) (212004722165640554294875350703488030461514472357904511839790127957760746637414738851060490640156816005506278302655067163912628677468573680533504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (70668240721880184764958450234496010153838157452634837279930042652586915545804912950353496880052272001835426100885022387970876225822857893511168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246857456399 : Int) * 70668240721880184764958450234496010153838157452634837279930042652586915545804912950353496880052272001835426100885022387970876225822857893511168000000000000000000000 ≤ (272955680921172178708137820557057924741341859038002445289608759809405687046765085233656502959482346480225498330884052790187480866170068375813933799705686911828461211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28176297597388268647003150230097146954355692627150363999407487814233712925176541514421876933080315118195395124787344090182896350720721436740534148729974591886196736 rfl
  have hInt115 : (272955680921172178708137820557057924741341859038002445289608759809405687046765085233656502959482346480225498330884052790187480866170068375813933799705686911828461211 : Int) * 1099511627776 < ((4246857456399 : Int)+1) * 70668240721880184764958450234496010153838157452634837279930042652586915545804912950353496880052272001835426100885022387970876225822857893511168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42491943124491916117955300004398863199482464825484473280522554838353202620628371435931619946971956883640030976097678297787979875102136456770633851270025408113803263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) + ((q11EdgeS002G000082F04LogK : Rat) * L2.lo))) = N3.frac (4246857456399) 1099511627776 := root129_rdn_cert (4246857456399 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (212004722165640554294875350703488030461514472357904511839790127957760746637414738851060490640156816005506278302655067163912628677468573680533504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246857456469 : Int)-1) * 212004722165640554294875350703488030461514472357904511839790127957760746637414738851060490640156816005506278302655067163912628677468573680533504000000000000000000000 < (818867042776885810972638960512722489505351457821010773764668433110825846841696087245147316352824643988061016391667300113620396706427520791803223840188491749580303407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 155876213920120135975440491921802210692712209271570512975442463103191795372821395547751165002795487792496283672179467061051025645281040114634378243385563858528632831 rfl
  have hInt119 : (818867042776885810972638960512722489505351457821010773764668433110825846841696087245147316352824643988061016391667300113620396706427520791803223840188491749580303407 : Int) * 1099511627776 ≤ (4246857456469 : Int) * 212004722165640554294875350703488030461514472357904511839790127957760746637414738851060490640156816005506278302655067163912628677468573680533504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56128508245520418319434858781685819768802263086333998864347664854568951264593343303309325637361328213009994630475600102861603032187533565899125756614436141471367168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) + ((q11EdgeS002G000082F04LogUp - q11EdgeS002G000082F04LogDown) / q11EdgeS002G000082F04LogDown)) + ((q11EdgeS002G000082F04LogK : Rat) * L2.hi))) = N3.frac (4246857456469) 1099511627776 := root129_rup_cert (4246857456469 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082F04LogPositive.lo = N3.frac (4246857456399) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G000082F04LogPositive.hi = N3.frac (4246857456469) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246857456399 : Int) * 1099511627776 = (4246857456399 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) + ((q11EdgeS002G000082F04LogK : Rat) * L2.lo))) = q11EdgeS002G000082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246857456469 : Int) * 1099511627776 = (4246857456469 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082F04LogY * q11EdgeS002G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082F04LogY) * q11EdgeS002G000082F04LogP6) / ((1 : Rat) - (q11EdgeS002G000082F04LogY ^ 2))))) + ((q11EdgeS002G000082F04LogUp - q11EdgeS002G000082F04LogDown) / q11EdgeS002G000082F04LogDown)) + ((q11EdgeS002G000082F04LogK : Rat) * L2.hi))) = q11EdgeS002G000082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082F04LogValue : QI := ⟨((4246857456399 : Rat) / 1099511627776), ((4246857456469 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082F04LogValue_exact : logI q11EdgeS002G000082F04LogArgument = q11EdgeS002G000082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082F04LogArgument q11EdgeS002G000082F04LogK q11EdgeS002G000082F04LogPositive q11EdgeS002G000082F04LogValue q11EdgeS002G000082F04LogK_exact q11EdgeS002G000082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F04LogArgument = N3.frac (292653252779380305600653839937138339640761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (292653252779380305600653839937138339640761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292653252779380305600653839937138339640760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F04LogPositive.lo = N3.frac (4246857456399) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082F04LogPositive.hi = N3.frac (4246857456469) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082F04LogValue.lo = N3.frac (4246857456399) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082F04LogValue.hi = N3.frac (4246857456469) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4246857456399 : Int) * 1099511627776 = (4246857456399 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082F04LogPositive.lo = q11EdgeS002G000082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4246857456469 : Int) * 1099511627776 = (4246857456469 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082F04LogPositive.hi = q11EdgeS002G000082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082F04AtanMagnitude : Rat := ((540861280149078684181 : Rat) / 11060217668750000000)
def q11EdgeS002G000082F04AtanReduced : Rat := ((11060217668750000000 : Rat) / 540861280149078684181)
def q11EdgeS002G000082F04AtanRatio : Rat := ((11060217668750000000 : Rat) / 540861280149078684181)
def q11EdgeS002G000082F04AtanDown : Rat := ((11242104379 : Rat) / 549755813888)
def q11EdgeS002G000082F04AtanUp : Rat := ((22484208759 : Rat) / 1099511627776)
def q11EdgeS002G000082F04AtanIndex : Nat := 0
theorem q11EdgeS002G000082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082F04AtanArgument = q11EdgeS002G000082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082F04AtanArgument = N3.frac (540861280149078684181) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (540861280149078684181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540861280149078684181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082F04AtanMagnitude = N3.frac (540861280149078684181) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (540861280149078684181 : Int) * 11060217668750000000 = (540861280149078684181 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082F04AtanArgument = q11EdgeS002G000082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082F04AtanMagnitude = q11EdgeS002G000082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G000082F04AtanMagnitude = N3.frac (540861280149078684181) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (540861280149078684181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529801062480328684180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (540861280149078684181 : Int) = (11060217668750000000 : Int) * 1 * (540861280149078684181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082F04AtanMagnitude) = N3.frac (11060217668750000000) (540861280149078684181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082F04AtanReduced = N3.frac (11060217668750000000) (540861280149078684181) := rfl
  have hInt14 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 540861280149078684181 = (11060217668750000000 : Int) * 540861280149078684181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082F04AtanMagnitude) = q11EdgeS002G000082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082F04AtanIndex_exact : atIdx q11EdgeS002G000082F04AtanReduced = q11EdgeS002G000082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G000082F04AtanReduced = N3.frac (11060217668750000000) (540861280149078684181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (540861280149078684181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540861280149078684180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 540861280149078684181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452379538799078684180 rfl
  have hBridge13 : q11EdgeS002G000082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082F04AtanIndex]
theorem q11EdgeS002G000082F04AtanRatio_exact : (q11EdgeS002G000082F04AtanReduced - (q11EdgeS002G000082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082F04AtanReduced * ((q11EdgeS002G000082F04AtanIndex : Rat) / 4)) = q11EdgeS002G000082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G000082F04AtanReduced = N3.frac (11060217668750000000) (540861280149078684181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 540861280149078684181) * (540861280149078684181 : Int) = (11060217668750000000 : Int) * 540861280149078684181 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082F04AtanReduced - ((q11EdgeS002G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (540861280149078684181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 540861280149078684181 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082F04AtanReduced * ((q11EdgeS002G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082F04AtanReduced * ((q11EdgeS002G000082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (540861280149078684181 : Int) = (11060217668750000000 : Int) * 540861280149078684181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F04AtanReduced - ((q11EdgeS002G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F04AtanReduced * ((q11EdgeS002G000082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (540861280149078684181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082F04AtanRatio = N3.frac (11060217668750000000) (540861280149078684181) := rfl
  have hInt35 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (540861280149078684181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 540861280149078684181 = (11060217668750000000 : Int) * 540861280149078684181 := rfl
  have hBridge38 : ((q11EdgeS002G000082F04AtanReduced - ((q11EdgeS002G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F04AtanReduced * ((q11EdgeS002G000082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082F04AtanDown_exact : rdn q11EdgeS002G000082F04AtanRatio = q11EdgeS002G000082F04AtanDown := by
  have hBridge1 : q11EdgeS002G000082F04AtanRatio = N3.frac (11060217668750000000) (540861280149078684181) := rfl
  have hInt2 : 0 < (540861280149078684181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22484208758 : Int) * 540861280149078684181 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 533181970706443742802 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((22484208758 : Int)+1) * 540861280149078684181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7679309442634941378 rfl
  have hBridge5 : (rdn q11EdgeS002G000082F04AtanRatio) = N3.frac (22484208758) 1099511627776 := root129_rdn_cert (22484208758 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22484208758 : Int) * 549755813888 = (11242104379 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082F04AtanRatio) = q11EdgeS002G000082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082F04AtanUp_exact : rup q11EdgeS002G000082F04AtanRatio = q11EdgeS002G000082F04AtanUp := by
  have hBridge1 : q11EdgeS002G000082F04AtanRatio = N3.frac (11060217668750000000) (540861280149078684181) := rfl
  have hInt2 : 0 < (540861280149078684181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22484208759 : Int)-1) * 540861280149078684181 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 533181970706443742801 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (22484208759 : Int) * 540861280149078684181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7679309442634941379 rfl
  have hBridge5 : (rup q11EdgeS002G000082F04AtanRatio) = N3.frac (22484208759) 1099511627776 := root129_rup_cert (22484208759 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F04AtanUp = N3.frac (22484208759) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22484208759 : Int) * 1099511627776 = (22484208759 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082F04AtanRatio) = q11EdgeS002G000082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082F04AtanH0 : Rat := ((794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087 : Rat) / (315 * 2 ^ 390))
def q11EdgeS002G000082F04AtanH1 : Rat := ((875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553 : Rat) / (315 * 2 ^ 312))
def q11EdgeS002G000082F04AtanH2 : Rat := ((1738720746490361736567247668893078508705549180730645383506718943459385447 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G000082F04AtanH3 : Rat := ((821827380012767367300325086769637131322948760269 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G000082F04AtanH4 : Rat := ((302128049067492295605565 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G000082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F04AtanP1 : Rat := ((126384910868330975641 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G000082F04AtanP2 : Rat := ((15973145695195965167198637877650935360881 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G000082F04AtanP3 : Rat := ((2018764594974206675584886440609749396147656996860025155299721 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G000082F04AtanP4 : Rat := ((255141383399957393358656157997283139843531472352430168829976978223319277705096161 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G000082F04AtanP5 : Rat := ((32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G000082F04AtanP6 : Rat := ((4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G000082F04AtanH6_exact : hsum (-q11EdgeS002G000082F04AtanDown ^ 2) 6 0 = q11EdgeS002G000082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge8 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (-126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082F04AtanH5_exact : hsum (-q11EdgeS002G000082F04AtanDown ^ 2) 5 1 = q11EdgeS002G000082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge8 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (-126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-126384910868330975641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH6)) = q11EdgeS002G000082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F04AtanDown ^ 2) 5 0 q11EdgeS002G000082F04AtanH6 q11EdgeS002G000082F04AtanH5 q11EdgeS002G000082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_554779309fd6e217 : q11EdgeS002G000082F04AtanH4 = N3.frac (302128049067492295605565) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanH4_exact : hsum (-q11EdgeS002G000082F04AtanDown ^ 2) 4 2 = q11EdgeS002G000082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge8 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (-126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F04AtanH4 = N3.frac (302128049067492295605565) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_554779309fd6e217
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-126384910868330975641 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-11489537351666452331 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH5) = N3.frac (-11489537351666452331) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-11489537351666452331 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (302128049067492295605565 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH5)) = N3.frac (302128049067492295605565) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (302128049067492295605565 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (302128049067492295605565 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH5)) = q11EdgeS002G000082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F04AtanDown ^ 2) 4 1 q11EdgeS002G000082F04AtanH5 q11EdgeS002G000082F04AtanH4 q11EdgeS002G000082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f301ae73e4c0282 : q11EdgeS002G000082F04AtanH3 = N3.frac (821827380012767367300325086769637131322948760269) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanH3_exact : hsum (-q11EdgeS002G000082F04AtanDown ^ 2) 3 3 = q11EdgeS002G000082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge8 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (-126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F04AtanH3 = N3.frac (821827380012767367300325086769637131322948760269) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f301ae73e4c0282
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F04AtanH4 = N3.frac (302128049067492295605565) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_554779309fd6e217
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-126384910868330975641 : Int) * (302128049067492295605565 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-38184426552217741321090233324581033359042165 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH4) = N3.frac (-38184426552217741321090233324581033359042165) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-38184426552217741321090233324581033359042165 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821827380012767367300325086769637131322948760269 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH4)) = N3.frac (821827380012767367300325086769637131322948760269) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821827380012767367300325086769637131322948760269 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821827380012767367300325086769637131322948760269 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH4)) = q11EdgeS002G000082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F04AtanDown ^ 2) 3 2 q11EdgeS002G000082F04AtanH4 q11EdgeS002G000082F04AtanH3 q11EdgeS002G000082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fd8cb67ca816012e : q11EdgeS002G000082F04AtanH2 = N3.frac (1738720746490361736567247668893078508705549180730645383506718943459385447) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanH2_exact : hsum (-q11EdgeS002G000082F04AtanDown ^ 2) 2 4 = q11EdgeS002G000082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge8 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (-126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F04AtanH2 = N3.frac (1738720746490361736567247668893078508705549180730645383506718943459385447) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fd8cb67ca816012e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F04AtanH3 = N3.frac (821827380012767367300325086769637131322948760269) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f301ae73e4c0282
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-126384910868330975641 : Int) * (821827380012767367300325086769637131322948760269 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-103866580172067573262161680146381062426056051258405678847432187607429 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH3) = N3.frac (-103866580172067573262161680146381062426056051258405678847432187607429) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-103866580172067573262161680146381062426056051258405678847432187607429 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1738720746490361736567247668893078508705549180730645383506718943459385447 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH3)) = N3.frac (1738720746490361736567247668893078508705549180730645383506718943459385447) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1738720746490361736567247668893078508705549180730645383506718943459385447 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1738720746490361736567247668893078508705549180730645383506718943459385447 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH3)) = q11EdgeS002G000082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F04AtanDown ^ 2) 2 3 q11EdgeS002G000082F04AtanH3 q11EdgeS002G000082F04AtanH2 q11EdgeS002G000082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_20aec9ffc00a3972 : q11EdgeS002G000082F04AtanH1 = N3.frac (875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanH1_exact : hsum (-q11EdgeS002G000082F04AtanDown ^ 2) 1 5 = q11EdgeS002G000082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge8 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (-126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F04AtanH1 = N3.frac (875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_20aec9ffc00a3972
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F04AtanH2 = N3.frac (1738720746490361736567247668893078508705549180730645383506718943459385447) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fd8cb67ca816012e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-126384910868330975641 : Int) * (1738720746490361736567247668893078508705549180730645383506718943459385447 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-219748066570102266110718938897214721481694837683515183130961701152391388427269650851786896527 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH2) = N3.frac (-219748066570102266110718938897214721481694837683515183130961701152391388427269650851786896527) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-219748066570102266110718938897214721481694837683515183130961701152391388427269650851786896527 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH2)) = N3.frac (875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH2)) = q11EdgeS002G000082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F04AtanDown ^ 2) 1 4 q11EdgeS002G000082F04AtanH2 q11EdgeS002G000082F04AtanH1 q11EdgeS002G000082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e1e4bf8db373ce61 : q11EdgeS002G000082F04AtanH0 = N3.frac (794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanH0_exact : hsum (-q11EdgeS002G000082F04AtanDown ^ 2) 0 6 = q11EdgeS002G000082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge8 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (-126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F04AtanH0 = N3.frac (794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1e4bf8db373ce61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F04AtanH1 = N3.frac (875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_20aec9ffc00a3972
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-126384910868330975641 : Int) * (875868684635365673716222402732208144783533831910162347490460322757179918013788580944503756573553 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-110696585640002982952540555700102549613133415242093513387253123609331415791921841908384251651456252507332843667822473 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH1) = N3.frac (-110696585640002982952540555700102549613133415242093513387253123609331415791921841908384251651456252507332843667822473) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-110696585640002982952540555700102549613133415242093513387253123609331415791921841908384251651456252507332843667822473 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH1)) = N3.frac (794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F04AtanDown ^ 2)) * q11EdgeS002G000082F04AtanH1)) = q11EdgeS002G000082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F04AtanDown ^ 2) 0 5 q11EdgeS002G000082F04AtanH1 q11EdgeS002G000082F04AtanH0 q11EdgeS002G000082F04AtanH1_exact hBridge33
theorem q11EdgeS002G000082F04AtanP0_exact : (q11EdgeS002G000082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b0f5bd290bcb96ad : q11EdgeS002G000082F04AtanP1 = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanP1_exact : (q11EdgeS002G000082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G000082F04AtanP1 = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0f5bd290bcb96ad
  have hBridge2 : q11EdgeS002G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge10 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (126384910868330975641 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F04AtanP0 * (q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126384910868330975641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (126384910868330975641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F04AtanP0 * (q11EdgeS002G000082F04AtanDown ^ 2)) = q11EdgeS002G000082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04AtanDown ^ 2) 0 q11EdgeS002G000082F04AtanP0 q11EdgeS002G000082F04AtanP1 q11EdgeS002G000082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69cfcd62fcf8cd95 : q11EdgeS002G000082F04AtanP2 = N3.frac (15973145695195965167198637877650935360881) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanP2_exact : (q11EdgeS002G000082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G000082F04AtanP2 = N3.frac (15973145695195965167198637877650935360881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69cfcd62fcf8cd95
  have hBridge2 : q11EdgeS002G000082F04AtanP1 = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b0f5bd290bcb96ad
  have hBridge3 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge10 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126384910868330975641 : Int) * (126384910868330975641 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (15973145695195965167198637877650935360881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F04AtanP1 * (q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (15973145695195965167198637877650935360881) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15973145695195965167198637877650935360881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (15973145695195965167198637877650935360881 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F04AtanP1 * (q11EdgeS002G000082F04AtanDown ^ 2)) = q11EdgeS002G000082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04AtanDown ^ 2) 1 q11EdgeS002G000082F04AtanP1 q11EdgeS002G000082F04AtanP2 q11EdgeS002G000082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_809e28a902faef63 : q11EdgeS002G000082F04AtanP3 = N3.frac (2018764594974206675584886440609749396147656996860025155299721) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanP3_exact : (q11EdgeS002G000082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G000082F04AtanP3 = N3.frac (2018764594974206675584886440609749396147656996860025155299721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_809e28a902faef63
  have hBridge2 : q11EdgeS002G000082F04AtanP2 = N3.frac (15973145695195965167198637877650935360881) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69cfcd62fcf8cd95
  have hBridge3 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge10 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15973145695195965167198637877650935360881 : Int) * (126384910868330975641 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2018764594974206675584886440609749396147656996860025155299721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F04AtanP2 * (q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (2018764594974206675584886440609749396147656996860025155299721) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2018764594974206675584886440609749396147656996860025155299721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2018764594974206675584886440609749396147656996860025155299721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F04AtanP2 * (q11EdgeS002G000082F04AtanDown ^ 2)) = q11EdgeS002G000082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04AtanDown ^ 2) 2 q11EdgeS002G000082F04AtanP2 q11EdgeS002G000082F04AtanP3 q11EdgeS002G000082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a4f4deaf1d722ed8 : q11EdgeS002G000082F04AtanP4 = N3.frac (255141383399957393358656157997283139843531472352430168829976978223319277705096161) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanP4_exact : (q11EdgeS002G000082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G000082F04AtanP4 = N3.frac (255141383399957393358656157997283139843531472352430168829976978223319277705096161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a4f4deaf1d722ed8
  have hBridge2 : q11EdgeS002G000082F04AtanP3 = N3.frac (2018764594974206675584886440609749396147656996860025155299721) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_809e28a902faef63
  have hBridge3 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge10 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2018764594974206675584886440609749396147656996860025155299721 : Int) * (126384910868330975641 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (255141383399957393358656157997283139843531472352430168829976978223319277705096161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F04AtanP3 * (q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (255141383399957393358656157997283139843531472352430168829976978223319277705096161) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255141383399957393358656157997283139843531472352430168829976978223319277705096161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (255141383399957393358656157997283139843531472352430168829976978223319277705096161 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F04AtanP3 * (q11EdgeS002G000082F04AtanDown ^ 2)) = q11EdgeS002G000082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04AtanDown ^ 2) 3 q11EdgeS002G000082F04AtanP3 q11EdgeS002G000082F04AtanP4 q11EdgeS002G000082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_351cc87864e651bb : q11EdgeS002G000082F04AtanP5 = N3.frac (32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanP5_exact : (q11EdgeS002G000082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G000082F04AtanP5 = N3.frac (32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_351cc87864e651bb
  have hBridge2 : q11EdgeS002G000082F04AtanP4 = N3.frac (255141383399957393358656157997283139843531472352430168829976978223319277705096161) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a4f4deaf1d722ed8
  have hBridge3 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge10 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255141383399957393358656157997283139843531472352430168829976978223319277705096161 : Int) * (126384910868330975641 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F04AtanP4 * (q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F04AtanP4 * (q11EdgeS002G000082F04AtanDown ^ 2)) = q11EdgeS002G000082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04AtanDown ^ 2) 4 q11EdgeS002G000082F04AtanP4 q11EdgeS002G000082F04AtanP5 q11EdgeS002G000082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b0462509db3c2bc5 : q11EdgeS002G000082F04AtanP6 = N3.frac (4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanP6_exact : (q11EdgeS002G000082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G000082F04AtanP6 = N3.frac (4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0462509db3c2bc5
  have hBridge2 : q11EdgeS002G000082F04AtanP5 = N3.frac (32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_351cc87864e651bb
  have hBridge3 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11242104379 : Int) * (11242104379 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (126384910868330975641 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F04AtanDown ^ 2) = (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanDown) := pow_two q11EdgeS002G000082F04AtanDown
  have hBridge10 : (q11EdgeS002G000082F04AtanDown ^ 2) = N3.frac (126384910868330975641) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32246020999826275537547801342385525380075652663082898639536351592282423762247424036440078958853614201 : Int) * (126384910868330975641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F04AtanP5 * (q11EdgeS002G000082F04AtanDown ^ 2)) = N3.frac (4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F04AtanP5 * (q11EdgeS002G000082F04AtanDown ^ 2)) = q11EdgeS002G000082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F04AtanDown ^ 2) 5 q11EdgeS002G000082F04AtanP5 q11EdgeS002G000082F04AtanP6 q11EdgeS002G000082F04AtanP5_exact hBridge19
def q11EdgeS002G000082F04AtanSeries : QI := ⟨((35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Rat) / (4095 * 2 ^ 507)), ((35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G000082F04AtanShifted : QI := ⟨((35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Rat) / (4095 * 2 ^ 507)), ((35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G000082F04AtanPositive : QI := ⟨((50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611 : Rat) / (78105926513671875 * 2 ^ 507)), ((50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS002G000082F04AtanValue : QI := ⟨((852313875363 : Rat) / 549755813888), ((213078468841 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_3c8be52dbd698c45 : q11EdgeS002G000082F04AtanSeries.lo = N3.frac (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae4b3eb681e9013e : q11EdgeS002G000082F04AtanSeries.hi = N3.frac (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanSeries_exact : atser q11EdgeS002G000082F04AtanRatio = q11EdgeS002G000082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082F04AtanRatio q11EdgeS002G000082F04AtanDown q11EdgeS002G000082F04AtanUp q11EdgeS002G000082F04AtanH0 q11EdgeS002G000082F04AtanP6 q11EdgeS002G000082F04AtanSeries
    q11EdgeS002G000082F04AtanDown_exact q11EdgeS002G000082F04AtanUp_exact q11EdgeS002G000082F04AtanH0_exact q11EdgeS002G000082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F04AtanDown = N3.frac (11242104379) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G000082F04AtanUp = N3.frac (22484208759) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082F04AtanH0 = N3.frac (794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e1e4bf8db373ce61
  have hBridge7 : q11EdgeS002G000082F04AtanP6 = N3.frac (4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b0462509db3c2bc5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11242104379 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11242104379 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (11242104379 : Int) * (794233748333672697936592907863195151760794410277341311312450341905984419497591844084203223446828443066154287440917588087 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (8928858700091565790625715393829169748541596400297621360383300225961314648739650250333706303037505513455765301529164320810980932973 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanH0) = N3.frac (8928858700091565790625715393829169748541596400297621360383300225961314648739650250333706303037505513455765301529164320810980932973) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11242104379 : Int) * (4075410489921372724767504622381447878771649894652451286421537476249882575785702956065823636008655832744541224053342677841 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (45816190114967599674799925472177216606299026421727211290163749701661413403476250567980840510614611819201298483276103848143892365739 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanP6) = N3.frac (45816190114967599674799925472177216606299026421727211290163749701661413403476250567980840510614611819201298483276103848143892365739) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (45816190114967599674799925472177216606299026421727211290163749701661413403476250567980840510614611819201298483276103848143892365739 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (45816190114967599674799925472177216606299026421727211290163749701661413403476250567980840510614611819201298483276103848143892365739 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanP6) / (13 : Rat)) = N3.frac (45816190114967599674799925472177216606299026421727211290163749701661413403476250567980840510614611819201298483276103848143892365739) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((8928858700091565790625715393829169748541596400297621360383300225961314648739650250333706303037505513455765301529164320810980932973 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (45816190114967599674799925472177216606299026421727211290163749701661413403476250567980840510614611819201298483276103848143892365739 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanH0) - ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanP6) / (13 : Rat))) = N3.frac (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((8928858700091565790625715393829169748541596400297621360383300225961314648739650250333706303037505513455765301529164320810980932973 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (45816190114967599674799925472177216606299026421727211290163749701661413403476250567980840510614611819201298483276103848143892365739 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (35081565422252077957586652705838290061165941403079815349136964116040218947166932516646852121613179025652496406666479442151855075127174329066784109376916841 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanH0) + ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanP6) / (13 : Rat))) = N3.frac (35081565422252077957586652705838290061165941403079815349136964116040218947166932516646852121613179025652496406666479442151855075127174329066784109376916841) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22484208759 : Int) * 549755813888 - (11242104379 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G000082F04AtanUp - q11EdgeS002G000082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((35081565422252077957586652705838290061165941403079815349136964116040218947166932516646852121613179025652496406666479442151855075127174329066784109376916841 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanH0) + ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F04AtanUp - q11EdgeS002G000082F04AtanDown)) = N3.frac (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082F04AtanSeries.lo = N3.frac (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c8be52dbd698c45
  have hBridge52 : q11EdgeS002G000082F04AtanSeries.hi = N3.frac (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae4b3eb681e9013e
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanH0) - ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanP6) / (13 : Rat))) = q11EdgeS002G000082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanH0) + ((q11EdgeS002G000082F04AtanDown * q11EdgeS002G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F04AtanUp - q11EdgeS002G000082F04AtanDown)) = q11EdgeS002G000082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_863f139cc7dd8c87 : q11EdgeS002G000082F04AtanShifted.lo = N3.frac (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ad95361d45de6b3 : q11EdgeS002G000082F04AtanShifted.hi = N3.frac (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanShifted_exact : atanS q11EdgeS002G000082F04AtanReduced = q11EdgeS002G000082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082F04AtanReduced q11EdgeS002G000082F04AtanRatio q11EdgeS002G000082F04AtanIndex q11EdgeS002G000082F04AtanSeries q11EdgeS002G000082F04AtanShifted
    q11EdgeS002G000082F04AtanIndex_exact q11EdgeS002G000082F04AtanRatio_exact q11EdgeS002G000082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F04AtanSeries.lo = N3.frac (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c8be52dbd698c45
  have hBridge5 : q11EdgeS002G000082F04AtanSeries.hi = N3.frac (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae4b3eb681e9013e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082F04AtanSeries.lo) = N3.frac (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082F04AtanSeries.hi) = N3.frac (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082F04AtanShifted.lo = N3.frac (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_863f139cc7dd8c87
  have hBridge17 : q11EdgeS002G000082F04AtanShifted.hi = N3.frac (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ad95361d45de6b3
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082F04AtanSeries.lo) = q11EdgeS002G000082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082F04AtanSeries.hi) = q11EdgeS002G000082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d36d38d2ef70a04e : q11EdgeS002G000082F04AtanPositive.lo = N3.frac (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e09f89db2836ea1d : q11EdgeS002G000082F04AtanPositive.hi = N3.frac (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F04AtanPositive_exact : atanP q11EdgeS002G000082F04AtanMagnitude = q11EdgeS002G000082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082F04AtanMagnitude q11EdgeS002G000082F04AtanReduced q11EdgeS002G000082F04AtanShifted q11EdgeS002G000082F04AtanPositive
    q11EdgeS002G000082F04AtanReduced_exact q11EdgeS002G000082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F04AtanMagnitude = N3.frac (540861280149078684181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (540861280149078684181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 529801062480328684180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082F04AtanShifted.lo = N3.frac (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_863f139cc7dd8c87
  have hBridge24 : q11EdgeS002G000082F04AtanShifted.hi = N3.frac (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ad95361d45de6b3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (35081565423812571159923565326383656352181934569832807218547737658858608565046070367045648534502907235130645774574132186651630480493001899917209588909297001 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F04AtanShifted.hi) = N3.frac (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (35081565422252077957557788506065860473370817450032343702674995729394530804054129354334805431168988987794668477144792236705758257082710383642453457186501271 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F04AtanShifted.lo) = N3.frac (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082F04AtanPositive.lo = N3.frac (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d36d38d2ef70a04e
  have hBridge46 : q11EdgeS002G000082F04AtanPositive.hi = N3.frac (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e09f89db2836ea1d
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F04AtanShifted.hi) = q11EdgeS002G000082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F04AtanShifted.lo) = q11EdgeS002G000082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082F04AtanValue_exact : atanI q11EdgeS002G000082F04AtanArgument = q11EdgeS002G000082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082F04AtanArgument q11EdgeS002G000082F04AtanMagnitude q11EdgeS002G000082F04AtanPositive q11EdgeS002G000082F04AtanValue
    q11EdgeS002G000082F04AtanMagnitude_exact q11EdgeS002G000082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F04AtanArgument = N3.frac (540861280149078684181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (540861280149078684181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540861280149078684181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F04AtanPositive.lo = N3.frac (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d36d38d2ef70a04e
  have hBridge10 : q11EdgeS002G000082F04AtanPositive.hi = N3.frac (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e09f89db2836ea1d
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1704627750726 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32166400240414241382023228548878352388335413700533598309797169351975770414936888751778300266656719778467100723882500287927521855941723066102931869778951431109205752283136 rfl
  have hInt13 : (50736618376242026914433983239394950528570821452686492078421048708644355883409172996697015726221819496703597387412568017425407861368064986527188947252143272907362326287611 : Int) * 1099511627776 < ((1704627750726 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 559514162258368377996331530489368628088290348651827258889544887168926597458478197066892672978479253595596960449429621210038362699391886419969303264248568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS002G000082F04AtanPositive.lo) = N3.frac (1704627750726) 1099511627776 := root129_rdn_cert (1704627750726 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1704627750728 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32166400420932184601537750508161206414474679721941057915860699328438882527761937911848210343420958421445155363484410358431288704123874886623849605385291564562749170122751 rfl
  have hInt17 : (50736618376271790960358068454496040091783057564847102952101203841009272531535198216236985944059177767744972577296697914829256815476719026870963985354832103628533961059077 : Int) * 1099511627776 ≤ (1704627750728 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 559513981740425158481809571206514601949024327244367652826014910705814484633429036996982596214240610617542320847519550706271514517240065899051567657908435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS002G000082F04AtanPositive.hi) = N3.frac (1704627750728) 1099511627776 := root129_rup_cert (1704627750728 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082F04AtanValue.lo = N3.frac (852313875363) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G000082F04AtanValue.hi = N3.frac (213078468841) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704627750726 : Int) * 549755813888 = (852313875363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082F04AtanPositive.lo) = q11EdgeS002G000082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704627750728 : Int) * 137438953472 = (213078468841 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082F04AtanPositive.hi) = q11EdgeS002G000082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082F04 : EV := ⟨⟨((7302021144117 : Rat) / 1099511627776), ((7302021144359 : Rat) / 1099511627776)⟩, ⟨((4246857456399 : Rat) / 2199023255552), ((4246857456469 : Rat) / 2199023255552)⟩, ⟨((852313875363 : Rat) / 549755813888), ((213078468841 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G000082F04AtU_exact : edge q11EdgeS002G000082F04U q11EdgeS002G000082Y = q11EdgeS002G000082F04 := by
  refine q11Edge082_exact q11EdgeS002G000082F04U q11EdgeS002G000082Y q11EdgeS002G000082F04LogArgument q11EdgeS002G000082F04AtanArgument q11EdgeS002G000082F04LogValue q11EdgeS002G000082F04AtanValue q11EdgeS002G000082F04
    q11EdgeS002G000082F04LogArgument_exact q11EdgeS002G000082F04AtanArgument_exact q11EdgeS002G000082F04LogValue_exact q11EdgeS002G000082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F04U = N3.frac (540861280149078684181) (78423583877207845000) := rfl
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
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (540861280149078684181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540861280149078684181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082F04LogValue.lo = N3.frac (4246857456399) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082F04LogValue.hi = N3.frac (4246857456469) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4246857456399 : Int) * (2199023255552 : Int) = (4246857456399 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.lo) = N3.frac (4246857456399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4246857456469 : Int) * (2199023255552 : Int) = (4246857456469 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.hi) = N3.frac (4246857456469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082F04AtanValue.lo = N3.frac (852313875363) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G000082F04AtanValue.hi = N3.frac (213078468841) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4246857456399 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047834200847 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.lo) - (1 : Rat)) = N3.frac (2047834200847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (540861280149078684181 : Int) * (2047834200847 : Int) * (172455284729712933923654205440000 : Int) = (1107594227403173932243120435701307 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.lo) - (1 : Rat))) = N3.frac (1107594227403173932243120435701307) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (852313875363 : Int) * (538922764780352918511419392 : Int) = (117834712295132974000078125 : Int) * 15684716775441569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082F04AtanValue.lo) = N3.frac (117834712295132974000078125) (538922764780352918511419392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1107594227403173932243120435701307 : Int) * 538922764780352918511419392 + (117834712295132974000078125 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (1145301335337616483923145435701307 : Int) * 172455284729712933923654205440000 * 538922764780352918511419392 := rfl
  have hBridge57 : ((q11EdgeS002G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F04AtanValue.lo)) = N3.frac (1145301335337616483923145435701307) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4246857456469 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047834200917 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.hi) - (1 : Rat)) = N3.frac (2047834200917) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (540861280149078684181 : Int) * (2047834200917 : Int) * (172455284729712933923654205440000 : Int) = (1107594227441034221853555943593977 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.hi) - (1 : Rat))) = N3.frac (1107594227441034221853555943593977) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134730691195088229627854848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (213078468841 : Int) * (134730691195088229627854848 : Int) = (29458678073817806680234375 : Int) * 15684716775441569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082F04AtanValue.hi) = N3.frac (29458678073817806680234375) (134730691195088229627854848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134730691195088229627854848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1107594227441034221853555943593977 : Int) * 134730691195088229627854848 + (29458678073817806680234375 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (1145301335375521014404255943593977 : Int) * 172455284729712933923654205440000 * 134730691195088229627854848 := rfl
  have hBridge77 : ((q11EdgeS002G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F04AtanValue.hi)) = N3.frac (1145301335375521014404255943593977) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7302021144117 : Int) * 172455284729712933923654205440000 ≤ (1145301335337616483923145435701307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7693888173069353461438304223232 rfl
  have hInt80 : (1145301335337616483923145435701307 : Int) * 1099511627776 < ((7302021144117 : Int)+1) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164761396556643580462215901216767 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F04AtanValue.lo))) = N3.frac (7302021144117) 1099511627776 := root129_rdn_cert (7302021144117 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7302021144359 : Int)-1) * 172455284729712933923654205440000 < (1145301335375521014404255943593977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122442277683075231068461991985151 rfl
  have hInt84 : (1145301335375521014404255943593977 : Int) * 1099511627776 ≤ (7302021144359 : Int) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50013007046637702855192213454848 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F04AtanValue.hi))) = N3.frac (7302021144359) 1099511627776 := root129_rup_cert (7302021144359 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082F04.g.lo = N3.frac (7302021144117) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7302021144117 : Int) * 1099511627776 = (7302021144117 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F04AtanValue.lo))) = q11EdgeS002G000082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082F04.g.hi = N3.frac (7302021144359) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7302021144359 : Int) * 1099511627776 = (7302021144359 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F04AtanValue.hi))) = q11EdgeS002G000082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082F04.l.lo = N3.frac (4246857456399) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4246857456399 : Int) * 2199023255552 = (4246857456399 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.lo) = q11EdgeS002G000082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082F04.l.hi = N3.frac (4246857456469) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4246857456469 : Int) * 2199023255552 = (4246857456469 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F04LogValue.hi) = q11EdgeS002G000082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082F04.a.lo = N3.frac (852313875363) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (852313875363 : Int) * 549755813888 = (852313875363 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G000082F04AtanValue.lo = q11EdgeS002G000082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082F04.a.hi = N3.frac (213078468841) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213078468841 : Int) * 137438953472 = (213078468841 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G000082F04AtanValue.hi = q11EdgeS002G000082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082F04_exact : edge (q11EdgeS002G000082X + frequencyEdge 4) q11EdgeS002G000082Y = q11EdgeS002G000082F04 := by
  rw [q11EdgeS002G000082F04U_exact]
  exact q11EdgeS002G000082F04AtU_exact

end Li2Lean.P0.Q11Data
end
