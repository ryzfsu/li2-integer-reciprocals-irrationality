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
def q11EdgeS002G000082P00U : Rat := ((168349256732341420431 : Rat) / 78423583877207845000)
def q11EdgeS002G000082P00LogArgument : Rat := ((28463800657211932756134617250894704225761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082P00AtanArgument : Rat := ((168349256732341420431 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082P00U_exact : q11EdgeS002G000082X - pinnedEdge 0 = q11EdgeS002G000082P00U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (8 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (168349256732341420431 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 0) = N3.frac (168349256732341420431) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P00U = N3.frac (168349256732341420431) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (168349256732341420431 : Int) * 78423583877207845000 = (168349256732341420431 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 0) = q11EdgeS002G000082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P00LogArgument_exact : q11EdgeS002G000082P00U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P00LogArgument := by
  have hBridge1 : q11EdgeS002G000082P00U = N3.frac (168349256732341420431) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (168349256732341420431 : Int) * (168349256732341420431 : Int) * (6150258508145454250710873329544025000000 : Int) = (28341472242331803071408054750894704225761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082P00U * q11EdgeS002G000082P00U) = N3.frac (28341472242331803071408054750894704225761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00U ^ 2) = (q11EdgeS002G000082P00U * q11EdgeS002G000082P00U) := pow_two q11EdgeS002G000082P00U
  have hBridge8 : (q11EdgeS002G000082P00U ^ 2) = N3.frac (28341472242331803071408054750894704225761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28341472242331803071408054750894704225761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (28463800657211932756134617250894704225761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P00U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (28463800657211932756134617250894704225761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P00LogArgument = N3.frac (28463800657211932756134617250894704225761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28463800657211932756134617250894704225761 : Int) * 6150258508145454250710873329544025000000 = (28463800657211932756134617250894704225761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082P00U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P00AtanArgument_exact : q11EdgeS002G000082P00U / q11EdgeS002G000082Y = q11EdgeS002G000082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P00U = N3.frac (168349256732341420431) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (168349256732341420431 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (168349256732341420431 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P00U / q11EdgeS002G000082Y) = N3.frac (168349256732341420431) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P00AtanArgument = N3.frac (168349256732341420431) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (168349256732341420431 : Int) * 11060217668750000000 = (168349256732341420431 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082P00U / q11EdgeS002G000082Y) = q11EdgeS002G000082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P00LogK : Int := 2
def q11EdgeS002G000082P00LogDown : Rat := ((318038255545 : Rat) / 274877906944)
def q11EdgeS002G000082P00LogUp : Rat := ((1272153022181 : Rat) / 1099511627776)
def q11EdgeS002G000082P00LogY : Rat := ((43160348601 : Rat) / 592916162489)
theorem q11EdgeS002G000082P00LogK_exact : logRed q11EdgeS002G000082P00LogArgument = q11EdgeS002G000082P00LogK := by
  have hBridge1 : q11EdgeS002G000082P00LogArgument = N3.frac (28463800657211932756134617250894704225761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-802189280614609706331625306807650464159 : Int) * 28463800657211932756134617250894704225761 + (3712584721849627345639000573143915877215 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P00LogArgument.num = (28463800657211932756134617250894704225761 : Int) ∧ q11EdgeS002G000082P00LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (-802189280614609706331625306807650464159) (3712584721849627345639000573143915877215) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 28463800657211932756134617250894704225761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (28463800657211932756134617250894704225761 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 28463800657211932756134617250894704225761 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (28463800657211932756134617250894704225761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (28463800657211932756134617250894704225761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P00LogArgument / pow2z (2 : Int)) = N3.frac (28463800657211932756134617250894704225761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24601034032581817002843493318176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24601034032581817002843493318176099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (28463800657211932756134617250894704225761 : Int) * 3 ≤ (4 : Int) * 24601034032581817002843493318176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13012734158691469742970121520020287322717 rfl
  have hBridge42 : (q11EdgeS002G000082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24601034032581817002843493318176100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24601034032581817002843493318176099999999 rfl
  have hInt45 : (2 : Int) * 24601034032581817002843493318176100000000 ≤ (28463800657211932756134617250894704225761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36189333906472164262716865116331912677283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G000082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 28463800657211932756134617250894704225761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G000082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G000082P00LogDown_exact : rdn (q11EdgeS002G000082P00LogArgument / pow2z q11EdgeS002G000082P00LogK) = q11EdgeS002G000082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogArgument = N3.frac (28463800657211932756134617250894704225761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24601034032581817002843493318176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28463800657211932756134617250894704225761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (28463800657211932756134617250894704225761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P00LogArgument / pow2z q11EdgeS002G000082P00LogK) = N3.frac (28463800657211932756134617250894704225761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24601034032581817002843493318176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1272153022180 : Int) * 24601034032581817002843493318176100000000 ≤ (28463800657211932756134617250894704225761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679690225567385047604495198644902337536 rfl
  have hInt18 : (28463800657211932756134617250894704225761 : Int) * 1099511627776 < ((1272153022180 : Int)+1) * 24601034032581817002843493318176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23921343807014431955238998119531197662463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P00LogArgument / pow2z q11EdgeS002G000082P00LogK)) = N3.frac (1272153022180) 1099511627776 := root129_rdn_cert (1272153022180 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P00LogDown = N3.frac (318038255545) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272153022180 : Int) * 274877906944 = (318038255545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P00LogArgument / pow2z q11EdgeS002G000082P00LogK)) = q11EdgeS002G000082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P00LogUp_exact : rup (q11EdgeS002G000082P00LogArgument / pow2z q11EdgeS002G000082P00LogK) = q11EdgeS002G000082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogArgument = N3.frac (28463800657211932756134617250894704225761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24601034032581817002843493318176100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28463800657211932756134617250894704225761 : Int) * 1 * (24601034032581817002843493318176100000000 : Int) = (28463800657211932756134617250894704225761 : Int) * 6150258508145454250710873329544025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P00LogArgument / pow2z q11EdgeS002G000082P00LogK) = N3.frac (28463800657211932756134617250894704225761) (24601034032581817002843493318176100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24601034032581817002843493318176100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1272153022181 : Int)-1) * 24601034032581817002843493318176100000000 < (28463800657211932756134617250894704225761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679690225567385047604495198644902337535 rfl
  have hInt18 : (28463800657211932756134617250894704225761 : Int) * 1099511627776 ≤ (1272153022181 : Int) * 24601034032581817002843493318176100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23921343807014431955238998119531197662464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P00LogArgument / pow2z q11EdgeS002G000082P00LogK)) = N3.frac (1272153022181) 1099511627776 := root129_rup_cert (1272153022181 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P00LogUp = N3.frac (1272153022181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272153022181 : Int) * 1099511627776 = (1272153022181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P00LogArgument / pow2z q11EdgeS002G000082P00LogK)) = q11EdgeS002G000082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P00LogY_exact : logCoordinate q11EdgeS002G000082P00LogDown = q11EdgeS002G000082P00LogY := by
  have hBridge1 : q11EdgeS002G000082P00LogDown = N3.frac (318038255545) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318038255545 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43160348601 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P00LogDown - (1 : Rat)) = N3.frac (43160348601) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318038255545 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (592916162489 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P00LogDown + (1 : Rat)) = N3.frac (592916162489) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43160348601 : Int) * 274877906944 * (592916162489 : Int) = (43160348601 : Int) * 274877906944 * (592916162489 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P00LogDown - (1 : Rat)) / (q11EdgeS002G000082P00LogDown + (1 : Rat))) = N3.frac (43160348601) (592916162489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P00LogDown = ((q11EdgeS002G000082P00LogDown - (1 : Rat)) / (q11EdgeS002G000082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P00LogDown = N3.frac (43160348601) (592916162489) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt23 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43160348601 : Int) * 592916162489 = (43160348601 : Int) * 592916162489 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P00LogDown = q11EdgeS002G000082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P00LogH0 : Rat := ((295845138750220452006021591614466905368994512947023509772333587432766100341454436421426621567591298027831184852442401876 : Rat) / 295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055)
def q11EdgeS002G000082P00LogH1 : Rat := ((842738442015762825843381843151827934319147578488341894168582862998195297350095202825850241707863 : Rat) / 2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365)
def q11EdgeS002G000082P00LogH2 : Rat := ((479733293253352562430494250913545170824746143628610661677493287923083936 : Rat) / 2389584672735899731861872442658720490374824171714354215720869480113810855)
def q11EdgeS002G000082P00LogH3 : Rat := ((195012175879481311535147017442525265209156792753 : Rat) / 1359458146237990550602121674835440613663172011051)
def q11EdgeS002G000082P00LogH4 : Rat := ((3883810674369743341341140 : Rat) / 34803407998327542816836979)
def q11EdgeS002G000082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P00LogP1 : Rat := ((1862815691359842657201 : Rat) / 351549575740682250675121)
def q11EdgeS002G000082P00LogP2 : Rat := ((3470082299976448577379800619723476397154401 : Rat) / 123587104203453686418374697712312783060288364641)
def q11EdgeS002G000082P00LogP3 : Rat := ((6464123758706180975927403096675899630872248209099336650911491601 : Rat) / 43446994049743631488397680775613099824996803122079167558561263274796561)
def q11EdgeS002G000082P00LogP4 : Rat := ((12041471168609839250452207685570367919509223593827138139940434773987950567370233668801 : Rat) / 15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881)
def q11EdgeS002G000082P00LogP5 : Rat := ((22431041439943550194651846579387464199537162227232008774536795831688251598764669892297740406624626811686001 : Rat) / 5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601)
def q11EdgeS002G000082P00LogP6 : Rat := ((41784895967869725012378596451692686731806748447011004372850997932682538418557784504960826176429096563195896763123770238693543201 : Rat) / 1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721)
theorem q11EdgeS002G000082P00LogH6_exact : hsum (q11EdgeS002G000082P00LogY ^ 2) 6 0 = q11EdgeS002G000082P00LogH6 := by
  have hBridge1 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt2 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge6 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge8 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P00LogH5_exact : hsum (q11EdgeS002G000082P00LogY ^ 2) 5 1 = q11EdgeS002G000082P00LogH5 := by
  have hBridge1 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt2 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge6 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge8 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1862815691359842657201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 351549575740682250675121 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH6)) = q11EdgeS002G000082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 5 0 q11EdgeS002G000082P00LogH6 q11EdgeS002G000082P00LogH5 q11EdgeS002G000082P00LogH6_exact hBridge32
theorem q11EdgeS002G000082P00LogH4_exact : hsum (q11EdgeS002G000082P00LogY ^ 2) 4 2 = q11EdgeS002G000082P00LogH4 := by
  have hBridge1 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt2 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge6 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge8 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogH4 = N3.frac (3883810674369743341341140) (34803407998327542816836979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3867045333147504757426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1862815691359842657201 : Int) * (1 : Int) * (3867045333147504757426331 : Int) = (1862815691359842657201 : Int) * 351549575740682250675121 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH5) = N3.frac (1862815691359842657201) (3867045333147504757426331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3867045333147504757426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34803407998327542816836979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3867045333147504757426331 + (1862815691359842657201 : Int) * 9) * (34803407998327542816836979 : Int) = (3883810674369743341341140 : Int) * 9 * 3867045333147504757426331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH5)) = N3.frac (3883810674369743341341140) (34803407998327542816836979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34803407998327542816836979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34803407998327542816836979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3883810674369743341341140 : Int) * 34803407998327542816836979 = (3883810674369743341341140 : Int) * 34803407998327542816836979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH5)) = q11EdgeS002G000082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 4 1 q11EdgeS002G000082P00LogH5 q11EdgeS002G000082P00LogH4 q11EdgeS002G000082P00LogH5_exact hBridge32
theorem q11EdgeS002G000082P00LogH3_exact : hsum (q11EdgeS002G000082P00LogY ^ 2) 3 3 = q11EdgeS002G000082P00LogH3 := by
  have hBridge1 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt2 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge6 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge8 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogH3 = N3.frac (195012175879481311535147017442525265209156792753) (1359458146237990550602121674835440613663172011051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P00LogH4 = N3.frac (3883810674369743341341140) (34803407998327542816836979) := rfl
  have hInt19 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34803407998327542816836979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1359458146237990550602121674835440613663172011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1862815691359842657201 : Int) * (3883810674369743341341140 : Int) * (1359458146237990550602121674835440613663172011051 : Int) = (803869274054090020558206751748034685846505460 : Int) * 351549575740682250675121 * 34803407998327542816836979 := rfl
  have hBridge23 : ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH4) = N3.frac (803869274054090020558206751748034685846505460) (1359458146237990550602121674835440613663172011051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1359458146237990550602121674835440613663172011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1359458146237990550602121674835440613663172011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1359458146237990550602121674835440613663172011051 + (803869274054090020558206751748034685846505460 : Int) * 7) * (1359458146237990550602121674835440613663172011051 : Int) = (195012175879481311535147017442525265209156792753 : Int) * 7 * 1359458146237990550602121674835440613663172011051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH4)) = N3.frac (195012175879481311535147017442525265209156792753) (1359458146237990550602121674835440613663172011051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1359458146237990550602121674835440613663172011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1359458146237990550602121674835440613663172011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195012175879481311535147017442525265209156792753 : Int) * 1359458146237990550602121674835440613663172011051 = (195012175879481311535147017442525265209156792753 : Int) * 1359458146237990550602121674835440613663172011051 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH4)) = q11EdgeS002G000082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 3 2 q11EdgeS002G000082P00LogH4 q11EdgeS002G000082P00LogH3 q11EdgeS002G000082P00LogH4_exact hBridge32
theorem q11EdgeS002G000082P00LogH2_exact : hsum (q11EdgeS002G000082P00LogY ^ 2) 2 4 = q11EdgeS002G000082P00LogH2 := by
  have hBridge1 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt2 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge6 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge8 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogH2 = N3.frac (479733293253352562430494250913545170824746143628610661677493287923083936) (2389584672735899731861872442658720490374824171714354215720869480113810855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P00LogH3 = N3.frac (195012175879481311535147017442525265209156792753) (1359458146237990550602121674835440613663172011051) := rfl
  have hInt19 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1359458146237990550602121674835440613663172011051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (477916934547179946372374488531744098074964834342870843144173896022762171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1862815691359842657201 : Int) * (195012175879481311535147017442525265209156792753 : Int) * (477916934547179946372374488531744098074964834342870843144173896022762171 : Int) = (363271741234523211623952476360214549956261857147963706663878380064353 : Int) * 351549575740682250675121 * 1359458146237990550602121674835440613663172011051 := rfl
  have hBridge23 : ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH3) = N3.frac (363271741234523211623952476360214549956261857147963706663878380064353) (477916934547179946372374488531744098074964834342870843144173896022762171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (477916934547179946372374488531744098074964834342870843144173896022762171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2389584672735899731861872442658720490374824171714354215720869480113810855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 477916934547179946372374488531744098074964834342870843144173896022762171 + (363271741234523211623952476360214549956261857147963706663878380064353 : Int) * 5) * (2389584672735899731861872442658720490374824171714354215720869480113810855 : Int) = (479733293253352562430494250913545170824746143628610661677493287923083936 : Int) * 5 * 477916934547179946372374488531744098074964834342870843144173896022762171 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH3)) = N3.frac (479733293253352562430494250913545170824746143628610661677493287923083936) (2389584672735899731861872442658720490374824171714354215720869480113810855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2389584672735899731861872442658720490374824171714354215720869480113810855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2389584672735899731861872442658720490374824171714354215720869480113810855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (479733293253352562430494250913545170824746143628610661677493287923083936 : Int) * 2389584672735899731861872442658720490374824171714354215720869480113810855 = (479733293253352562430494250913545170824746143628610661677493287923083936 : Int) * 2389584672735899731861872442658720490374824171714354215720869480113810855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH3)) = q11EdgeS002G000082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 2 3 q11EdgeS002G000082P00LogH3 q11EdgeS002G000082P00LogH2 q11EdgeS002G000082P00LogH3_exact hBridge32
theorem q11EdgeS002G000082P00LogH1_exact : hsum (q11EdgeS002G000082P00LogY ^ 2) 1 5 = q11EdgeS002G000082P00LogH1 := by
  have hBridge1 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt2 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge6 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge8 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogH1 = N3.frac (842738442015762825843381843151827934319147578488341894168582862998195297350095202825850241707863) (2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P00LogH2 = N3.frac (479733293253352562430494250913545170824746143628610661677493287923083936) (2389584672735899731861872442658720490374824171714354215720869480113810855) := rfl
  have hInt19 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2389584672735899731861872442658720490374824171714354215720869480113810855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840057477896742591559453878932866791350837288558034392978245891793566668664353429439739848238455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1862815691359842657201 : Int) * (479733293253352562430494250913545170824746143628610661677493287923083936 : Int) * (840057477896742591559453878932866791350837288558034392978245891793566668664353429439739848238455 : Int) = (893654706340078094642654739653714322770096643435833730112323734876209561913924462036797823136 : Int) * 351549575740682250675121 * 2389584672735899731861872442658720490374824171714354215720869480113810855 := rfl
  have hBridge23 : ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH2) = N3.frac (893654706340078094642654739653714322770096643435833730112323734876209561913924462036797823136) (840057477896742591559453878932866791350837288558034392978245891793566668664353429439739848238455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (840057477896742591559453878932866791350837288558034392978245891793566668664353429439739848238455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 840057477896742591559453878932866791350837288558034392978245891793566668664353429439739848238455 + (893654706340078094642654739653714322770096643435833730112323734876209561913924462036797823136 : Int) * 3) * (2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365 : Int) = (842738442015762825843381843151827934319147578488341894168582862998195297350095202825850241707863 : Int) * 3 * 840057477896742591559453878932866791350837288558034392978245891793566668664353429439739848238455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH2)) = N3.frac (842738442015762825843381843151827934319147578488341894168582862998195297350095202825850241707863) (2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (842738442015762825843381843151827934319147578488341894168582862998195297350095202825850241707863 : Int) * 2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365 = (842738442015762825843381843151827934319147578488341894168582862998195297350095202825850241707863 : Int) * 2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH2)) = q11EdgeS002G000082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 1 4 q11EdgeS002G000082P00LogH2 q11EdgeS002G000082P00LogH1 q11EdgeS002G000082P00LogH2_exact hBridge32
theorem q11EdgeS002G000082P00LogH0_exact : hsum (q11EdgeS002G000082P00LogY ^ 2) 0 6 = q11EdgeS002G000082P00LogH0 := by
  have hBridge1 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt2 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge6 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge8 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P00LogH0 = N3.frac (295845138750220452006021591614466905368994512947023509772333587432766100341454436421426621567591298027831184852442401876) (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P00LogH1 = N3.frac (842738442015762825843381843151827934319147578488341894168582862998195297350095202825850241707863) (2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365) := rfl
  have hInt19 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1862815691359842657201 : Int) * (842738442015762825843381843151827934319147578488341894168582862998195297350095202825850241707863 : Int) * (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 : Int) = (523288797833036633871978321302068362560552093239492768815469070141644629553330267211273980808242276502192846098423821 : Int) * 351549575740682250675121 * 2520172433690227774678361636798600374052511865674103178934737675380700005993060288319219544715365 := rfl
  have hBridge23 : ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH1) = N3.frac (523288797833036633871978321302068362560552093239492768815469070141644629553330267211273980808242276502192846098423821) (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 + (523288797833036633871978321302068362560552093239492768815469070141644629553330267211273980808242276502192846098423821 : Int) * 1) * (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 : Int) = (295845138750220452006021591614466905368994512947023509772333587432766100341454436421426621567591298027831184852442401876 : Int) * 1 * 295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH1)) = N3.frac (295845138750220452006021591614466905368994512947023509772333587432766100341454436421426621567591298027831184852442401876) (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (295845138750220452006021591614466905368994512947023509772333587432766100341454436421426621567591298027831184852442401876 : Int) * 295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 = (295845138750220452006021591614466905368994512947023509772333587432766100341454436421426621567591298027831184852442401876 : Int) * 295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P00LogY ^ 2) * q11EdgeS002G000082P00LogH1)) = q11EdgeS002G000082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 0 5 q11EdgeS002G000082P00LogH1 q11EdgeS002G000082P00LogH0 q11EdgeS002G000082P00LogH1_exact hBridge32
theorem q11EdgeS002G000082P00LogP0_exact : (q11EdgeS002G000082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P00LogP0 := by
  have hBridge1 : q11EdgeS002G000082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P00LogP1_exact : (q11EdgeS002G000082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P00LogP1 := by
  have hBridge1 : q11EdgeS002G000082P00LogP1 = N3.frac (1862815691359842657201) (351549575740682250675121) := rfl
  have hBridge2 : q11EdgeS002G000082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt4 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge8 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge10 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1862815691359842657201 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 1 * 351549575740682250675121 := rfl
  have hBridge15 : (q11EdgeS002G000082P00LogP0 * (q11EdgeS002G000082P00LogY ^ 2)) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1862815691359842657201 : Int) * 351549575740682250675121 = (1862815691359842657201 : Int) * 351549575740682250675121 := rfl
  have hBridge19 : (q11EdgeS002G000082P00LogP0 * (q11EdgeS002G000082P00LogY ^ 2)) = q11EdgeS002G000082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 0 q11EdgeS002G000082P00LogP0 q11EdgeS002G000082P00LogP1 q11EdgeS002G000082P00LogP0_exact hBridge19
theorem q11EdgeS002G000082P00LogP2_exact : (q11EdgeS002G000082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P00LogP2 := by
  have hBridge1 : q11EdgeS002G000082P00LogP2 = N3.frac (3470082299976448577379800619723476397154401) (123587104203453686418374697712312783060288364641) := rfl
  have hBridge2 : q11EdgeS002G000082P00LogP1 = N3.frac (1862815691359842657201) (351549575740682250675121) := rfl
  have hBridge3 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt4 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge8 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge10 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge9.trans hBridge8
  have hInt11 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123587104203453686418374697712312783060288364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1862815691359842657201 : Int) * (1862815691359842657201 : Int) * (123587104203453686418374697712312783060288364641 : Int) = (3470082299976448577379800619723476397154401 : Int) * 351549575740682250675121 * 351549575740682250675121 := rfl
  have hBridge15 : (q11EdgeS002G000082P00LogP1 * (q11EdgeS002G000082P00LogY ^ 2)) = N3.frac (3470082299976448577379800619723476397154401) (123587104203453686418374697712312783060288364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123587104203453686418374697712312783060288364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123587104203453686418374697712312783060288364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3470082299976448577379800619723476397154401 : Int) * 123587104203453686418374697712312783060288364641 = (3470082299976448577379800619723476397154401 : Int) * 123587104203453686418374697712312783060288364641 := rfl
  have hBridge19 : (q11EdgeS002G000082P00LogP1 * (q11EdgeS002G000082P00LogY ^ 2)) = q11EdgeS002G000082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 1 q11EdgeS002G000082P00LogP1 q11EdgeS002G000082P00LogP2 q11EdgeS002G000082P00LogP1_exact hBridge19
theorem q11EdgeS002G000082P00LogP3_exact : (q11EdgeS002G000082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P00LogP3 := by
  have hBridge1 : q11EdgeS002G000082P00LogP3 = N3.frac (6464123758706180975927403096675899630872248209099336650911491601) (43446994049743631488397680775613099824996803122079167558561263274796561) := rfl
  have hBridge2 : q11EdgeS002G000082P00LogP2 = N3.frac (3470082299976448577379800619723476397154401) (123587104203453686418374697712312783060288364641) := rfl
  have hBridge3 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt4 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge8 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge10 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge9.trans hBridge8
  have hInt11 : (123587104203453686418374697712312783060288364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43446994049743631488397680775613099824996803122079167558561263274796561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3470082299976448577379800619723476397154401 : Int) * (1862815691359842657201 : Int) * (43446994049743631488397680775613099824996803122079167558561263274796561 : Int) = (6464123758706180975927403096675899630872248209099336650911491601 : Int) * 123587104203453686418374697712312783060288364641 * 351549575740682250675121 := rfl
  have hBridge15 : (q11EdgeS002G000082P00LogP2 * (q11EdgeS002G000082P00LogY ^ 2)) = N3.frac (6464123758706180975927403096675899630872248209099336650911491601) (43446994049743631488397680775613099824996803122079167558561263274796561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43446994049743631488397680775613099824996803122079167558561263274796561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43446994049743631488397680775613099824996803122079167558561263274796561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6464123758706180975927403096675899630872248209099336650911491601 : Int) * 43446994049743631488397680775613099824996803122079167558561263274796561 = (6464123758706180975927403096675899630872248209099336650911491601 : Int) * 43446994049743631488397680775613099824996803122079167558561263274796561 := rfl
  have hBridge19 : (q11EdgeS002G000082P00LogP2 * (q11EdgeS002G000082P00LogY ^ 2)) = q11EdgeS002G000082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 2 q11EdgeS002G000082P00LogP2 q11EdgeS002G000082P00LogP3 q11EdgeS002G000082P00LogP2_exact hBridge19
theorem q11EdgeS002G000082P00LogP4_exact : (q11EdgeS002G000082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P00LogP4 := by
  have hBridge1 : q11EdgeS002G000082P00LogP4 = N3.frac (12041471168609839250452207685570367919509223593827138139940434773987950567370233668801) (15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881) := rfl
  have hBridge2 : q11EdgeS002G000082P00LogP3 = N3.frac (6464123758706180975927403096675899630872248209099336650911491601) (43446994049743631488397680775613099824996803122079167558561263274796561) := rfl
  have hBridge3 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt4 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge8 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge10 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge9.trans hBridge8
  have hInt11 : (43446994049743631488397680775613099824996803122079167558561263274796561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6464123758706180975927403096675899630872248209099336650911491601 : Int) * (1862815691359842657201 : Int) * (15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881 : Int) = (12041471168609839250452207685570367919509223593827138139940434773987950567370233668801 : Int) * 43446994049743631488397680775613099824996803122079167558561263274796561 * 351549575740682250675121 := rfl
  have hBridge15 : (q11EdgeS002G000082P00LogP3 * (q11EdgeS002G000082P00LogY ^ 2)) = N3.frac (12041471168609839250452207685570367919509223593827138139940434773987950567370233668801) (15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12041471168609839250452207685570367919509223593827138139940434773987950567370233668801 : Int) * 15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881 = (12041471168609839250452207685570367919509223593827138139940434773987950567370233668801 : Int) * 15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881 := rfl
  have hBridge19 : (q11EdgeS002G000082P00LogP3 * (q11EdgeS002G000082P00LogY ^ 2)) = q11EdgeS002G000082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 3 q11EdgeS002G000082P00LogP3 q11EdgeS002G000082P00LogP4 q11EdgeS002G000082P00LogP3_exact hBridge19
theorem q11EdgeS002G000082P00LogP5_exact : (q11EdgeS002G000082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P00LogP5 := by
  have hBridge1 : q11EdgeS002G000082P00LogP5 = N3.frac (22431041439943550194651846579387464199537162227232008774536795831688251598764669892297740406624626811686001) (5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601) := rfl
  have hBridge2 : q11EdgeS002G000082P00LogP4 = N3.frac (12041471168609839250452207685570367919509223593827138139940434773987950567370233668801) (15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881) := rfl
  have hBridge3 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt4 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge8 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge10 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge9.trans hBridge8
  have hInt11 : (15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12041471168609839250452207685570367919509223593827138139940434773987950567370233668801 : Int) * (1862815691359842657201 : Int) * (5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601 : Int) = (22431041439943550194651846579387464199537162227232008774536795831688251598764669892297740406624626811686001 : Int) * 15273772325395319846535525071506668933651587064691534417786288941701212157533698717086179058881 * 351549575740682250675121 := rfl
  have hBridge15 : (q11EdgeS002G000082P00LogP4 * (q11EdgeS002G000082P00LogY ^ 2)) = N3.frac (22431041439943550194651846579387464199537162227232008774536795831688251598764669892297740406624626811686001) (5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22431041439943550194651846579387464199537162227232008774536795831688251598764669892297740406624626811686001 : Int) * 5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601 = (22431041439943550194651846579387464199537162227232008774536795831688251598764669892297740406624626811686001 : Int) * 5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601 := rfl
  have hBridge19 : (q11EdgeS002G000082P00LogP4 * (q11EdgeS002G000082P00LogY ^ 2)) = q11EdgeS002G000082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 4 q11EdgeS002G000082P00LogP4 q11EdgeS002G000082P00LogP5 q11EdgeS002G000082P00LogP4_exact hBridge19
theorem q11EdgeS002G000082P00LogP6_exact : (q11EdgeS002G000082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P00LogP6 := by
  have hBridge1 : q11EdgeS002G000082P00LogP6 = N3.frac (41784895967869725012378596451692686731806748447011004372850997932682538418557784504960826176429096563195896763123770238693543201) (1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721) := rfl
  have hBridge2 : q11EdgeS002G000082P00LogP5 = N3.frac (22431041439943550194651846579387464199537162227232008774536795831688251598764669892297740406624626811686001) (5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601) := rfl
  have hBridge3 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hInt4 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge8 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge10 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge9.trans hBridge8
  have hInt11 : (5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22431041439943550194651846579387464199537162227232008774536795831688251598764669892297740406624626811686001 : Int) * (1862815691359842657201 : Int) * (1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721 : Int) = (41784895967869725012378596451692686731806748447011004372850997932682538418557784504960826176429096563195896763123770238693543201 : Int) * 5369488180952498461311811150784815218298799288250618490973056697502262831125474657349369956123328286387799854660799601 * 351549575740682250675121 := rfl
  have hBridge15 : (q11EdgeS002G000082P00LogP5 * (q11EdgeS002G000082P00LogY ^ 2)) = N3.frac (41784895967869725012378596451692686731806748447011004372850997932682538418557784504960826176429096563195896763123770238693543201) (1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41784895967869725012378596451692686731806748447011004372850997932682538418557784504960826176429096563195896763123770238693543201 : Int) * 1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721 = (41784895967869725012378596451692686731806748447011004372850997932682538418557784504960826176429096563195896763123770238693543201 : Int) * 1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721 := rfl
  have hBridge19 : (q11EdgeS002G000082P00LogP5 * (q11EdgeS002G000082P00LogY ^ 2)) = q11EdgeS002G000082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00LogY ^ 2) 5 q11EdgeS002G000082P00LogP5 q11EdgeS002G000082P00LogP6 q11EdgeS002G000082P00LogP5_exact hBridge19
def q11EdgeS002G000082P00LogPositive : QI := ⟨((842302329965 : Rat) / 549755813888), ((421151164983 : Rat) / 274877906944)⟩
theorem q11EdgeS002G000082P00LogPositive_exact : logPos q11EdgeS002G000082P00LogArgument q11EdgeS002G000082P00LogK = q11EdgeS002G000082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P00LogArgument q11EdgeS002G000082P00LogK q11EdgeS002G000082P00LogDown q11EdgeS002G000082P00LogUp q11EdgeS002G000082P00LogY q11EdgeS002G000082P00LogH0 q11EdgeS002G000082P00LogP6 q11EdgeS002G000082P00LogPositive
    q11EdgeS002G000082P00LogDown_exact q11EdgeS002G000082P00LogUp_exact q11EdgeS002G000082P00LogY_exact q11EdgeS002G000082P00LogH0_exact q11EdgeS002G000082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P00LogDown = N3.frac (318038255545) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G000082P00LogUp = N3.frac (1272153022181) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P00LogY = N3.frac (43160348601) (592916162489) := rfl
  have hBridge7 : q11EdgeS002G000082P00LogH0 = N3.frac (295845138750220452006021591614466905368994512947023509772333587432766100341454436421426621567591298027831184852442401876) (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055) := rfl
  have hBridge8 : q11EdgeS002G000082P00LogP6 = N3.frac (41784895967869725012378596451692686731806748447011004372850997932682538418557784504960826176429096563195896763123770238693543201) (1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318038255545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318038255544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (592916162489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592916162488 rfl
  have hInt15 : (0 : Int) * 592916162489 ≤ (43160348601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43160348601 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G000082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43160348601 : Int) * (295845138750220452006021591614466905368994512947023509772333587432766100341454436421426621567591298027831184852442401876 : Int) * (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 : Int) = (12768779320370728174179681645213250030503481715649742527116447778859097540432518607306763932598945506775277738210284811241896375476 : Int) * 592916162489 * 295321849952387415372149613293164837006433960853784017003518118362624455711901106154215347586783055751328992006343978055 := rfl
  have hBridge21 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0) = N3.frac (12768779320370728174179681645213250030503481715649742527116447778859097540432518607306763932598945506775277738210284811241896375476) (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (12768779320370728174179681645213250030503481715649742527116447778859097540432518607306763932598945506775277738210284811241896375476 : Int) * (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 : Int) = (25537558640741456348359363290426500061006963431299485054232895557718195080865037214613527865197891013550555476420569622483792750952 : Int) * 1 * 175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) = N3.frac (25537558640741456348359363290426500061006963431299485054232895557718195080865037214613527865197891013550555476420569622483792750952) (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1119213030983787280943759462198566990455126512930575324631132219207737407483839788703566251482669220953747548154107466518841679743771082543232944966468569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43160348601 : Int) * (41784895967869725012378596451692686731806748447011004372850997932682538418557784504960826176429096563195896763123770238693543201 : Int) * (1119213030983787280943759462198566990455126512930575324631132219207737407483839788703566251482669220953747548154107466518841679743771082543232944966468569 : Int) = (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801 : Int) * 592916162489 * 1887641291958458520103679086197464654884152570447598488101689760526398190148223811988253420928696657993301390889363353825971435946235937426721 := rfl
  have hBridge31 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) = N3.frac (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801) (1119213030983787280943759462198566990455126512930575324631132219207737407483839788703566251482669220953747548154107466518841679743771082543232944966468569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (592916162489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43160348601 : Int) * (43160348601 : Int) * (351549575740682250675121 : Int) = (1862815691359842657201 : Int) * 592916162489 * 592916162489 := rfl
  have hBridge36 : (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) = N3.frac (1862815691359842657201) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G000082P00LogY ^ 2) = (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogY) := pow_two q11EdgeS002G000082P00LogY
  have hBridge38 : (q11EdgeS002G000082P00LogY ^ 2) = N3.frac (1862815691359842657201) (351549575740682250675121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 351549575740682250675121 - (1862815691359842657201 : Int) * 1) * (351549575740682250675121 : Int) = (349686760049322408017920 : Int) * 1 * 351549575740682250675121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2)) = N3.frac (349686760049322408017920) (351549575740682250675121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1119213030983787280943759462198566990455126512930575324631132219207737407483839788703566251482669220953747548154107466518841679743771082543232944966468569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (351549575740682250675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1113282466022363719270589367304781571529628414355718140964795426279209381540101286376297663957284174734073314762260529040941845181067154518581816726650880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (349686760049322408017920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801 : Int) * 351549575740682250675121 * (1113282466022363719270589367304781571529628414355718140964795426279209381540101286376297663957284174734073314762260529040941845181067154518581816726650880 : Int) = (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801 : Int) * 1119213030983787280943759462198566990455126512930575324631132219207737407483839788703566251482669220953747548154107466518841679743771082543232944966468569 * (349686760049322408017920 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))) = N3.frac (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801) (1113282466022363719270589367304781571529628414355718140964795426279209381540101286376297663957284174734073314762260529040941845181067154518581816726650880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1113282466022363719270589367304781571529628414355718140964795426279209381540101286376297663957284174734073314762260529040941845181067154518581816726650880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801 : Int) * (556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440 : Int) = (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801 : Int) * 1 * 1113282466022363719270589367304781571529628414355718140964795426279209381540101286376297663957284174734073314762260529040941845181067154518581816726650880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2)))) = N3.frac (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801) (556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G000082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G000082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G000082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G000082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1272153022181 : Int) * 274877906944 - (318038255545 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G000082P00LogUp - q11EdgeS002G000082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1272153022180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318038255545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1272153022180 : Int) = (1 : Int) * 1099511627776 * (318038255545 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G000082P00LogUp - q11EdgeS002G000082P00LogDown) / q11EdgeS002G000082P00LogDown) = N3.frac (1) (1272153022180) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((25537558640741456348359363290426500061006963431299485054232895557718195080865037214613527865197891013550555476420569622483792750952 : Int) * 556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440 - (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801 : Int) * 175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895) * (6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840 : Int) = (893014614065025937562504037263328165944763042253330736324367438558475871247704013209814446741926211993226504037291264858585189300292674395143656703776173 : Int) * 175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 * 556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) = N3.frac (893014614065025937562504037263328165944763042253330736324367438558475871247704013209814446741926211993226504037291264858585189300292674395143656703776173) (6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G000082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((893014614065025937562504037263328165944763042253330736324367438558475871247704013209814446741926211993226504037291264858585189300292674395143656703776173 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840) * (583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 : Int) = (894677089830159730905149187595090213588856074070794491816404974764597213528120357935291527577280996652440251093128873585651058402465638233498237581202835078724102423581 : Int) * 6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) + ((q11EdgeS002G000082P00LogK : Rat) * L2.lo)) = N3.frac (894677089830159730905149187595090213588856074070794491816404974764597213528120357935291527577280996652440251093128873585651058402465638233498237581202835078724102423581) (583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1224610712624600091197648304035259728682591255791289955061274968907130319694111415013927430353012592207480646238486581945036029699173869970439998399315968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((25537558640741456348359363290426500061006963431299485054232895557718195080865037214613527865197891013550555476420569622483792750952 : Int) * 556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440 + (1803450676229776626888269263046158015867066657537310325215384451005308689210529226896345471623645737027025930949229445211442303363013411801 : Int) * 175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895) * (1224610712624600091197648304035259728682591255791289955061274968907130319694111415013927430353012592207480646238486581945036029699173869970439998399315968 : Int) = (178602922813013122695476218469823941573710011545935962358166651877126121941125226000195415676983586318720444848701171885813214469617465225163528599767159 : Int) * 175101097972921813686272196520548636891567998672030069396169087551749376407362740427631584922062676312646926602130028211285030178895 * 556641233011181859635294683652390785764814207177859070482397713139604690770050643188148831978642087367036657381130264520470922590533577259290908363325440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) = N3.frac (178602922813013122695476218469823941573710011545935962358166651877126121941125226000195415676983586318720444848701171885813214469617465225163528599767159) (1224610712624600091197648304035259728682591255791289955061274968907130319694111415013927430353012592207480646238486581945036029699173869970439998399315968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1224610712624600091197648304035259728682591255791289955061274968907130319694111415013927430353012592207480646238486581945036029699173869970439998399315968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1272153022180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((178602922813013122695476218469823941573710011545935962358166651877126121941125226000195415676983586318720444848701171885813214469617465225163528599767159 : Int) * 1272153022180 + (1 : Int) * 1224610712624600091197648304035259728682591255791289955061274968907130319694111415013927430353012592207480646238486581945036029699173869970439998399315968) * (6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840 : Int) = (893014614069878755808820395282543991313093042609210459166555119084735612577440045388228386824889865750254422026706194923152861948772296255435096147110483 : Int) * 1224610712624600091197648304035259728682591255791289955061274968907130319694111415013927430353012592207480646238486581945036029699173869970439998399315968 * 1272153022180 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) + ((q11EdgeS002G000082P00LogUp - q11EdgeS002G000082P00LogDown) / q11EdgeS002G000082P00LogDown)) = N3.frac (893014614069878755808820395282543991313093042609210459166555119084735612577440045388228386824889865750254422026706194923152861948772296255435096147110483) (6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G000082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((893014614069878755808820395282543991313093042609210459166555119084735612577440045388228386824889865750254422026706194923152861948772296255435096147110483 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840) * (583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 : Int) = (894677089830622531718687020345931528503588671745758664191989919783763458118912897709946416043153262268587024650119025561916248442182786793043926185588787904242176457699 : Int) * 6123053563123000455988241520176298643412956278956449775306374844535651598470557075069637151765062961037403231192432909725180148495869349852199991996579840 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) + ((q11EdgeS002G000082P00LogUp - q11EdgeS002G000082P00LogDown) / q11EdgeS002G000082P00LogDown)) + ((q11EdgeS002G000082P00LogK : Rat) * L2.hi)) = N3.frac (894677089830622531718687020345931528503588671745758664191989919783763458118912897709946416043153262268587024650119025561916248442182786793043926185588787904242176457699) (583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1684604659930 : Int) * 583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 ≤ (894677089830159730905149187595090213588856074070794491816404974764597213528120357935291527577280996652440251093128873585651058402465638233498237581202835078724102423581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 441790373975768266432855991556202348793387344328796387591146013313702864462485616834431845186813022523988122032063488782934199784086638835307900314010960956091956985856 rfl
  have hInt114 : (894677089830159730905149187595090213588856074070794491816404974764597213528120357935291527577280996652440251093128873585651058402465638233498237581202835078724102423581 : Int) * 1099511627776 < ((1684604659930 : Int)+1) * 583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142149518137249812942243335548013143780632686547024704566825830838333001175346745824034222295664447972895578452444349440063479782856467801902944869989039043908043014143 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) + ((q11EdgeS002G000082P00LogK : Rat) * L2.lo))) = N3.frac (1684604659930) 1099511627776 := root129_rdn_cert (1684604659930 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1684604659932 : Int)-1) * 583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 < (894677089830622531718687020345931528503588671745758664191989919783763458118912897709946416043153262268587024650119025561916248442182786793043926185588787904242176457699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366705357691789732294534659821851969588137444613031033616115277536927428372673899922907969006910134603819924172518068175320623544437272649309739264135052717653097447423 rfl
  have hInt118 : (894677089830622531718687020345931528503588671745758664191989919783763458118912897709946416043153262268587024650119025561916248442182786793043926185588787904242176457699 : Int) * 1099511627776 ≤ (1684604659932 : Int) * 583939892113018079375099327104215492574020030875821092157971844152035865637832362658466067482477470496883700484507838222997679566943106637210845184000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217234534421228347080564667282363522985882586262790058541856566615108437265158462735558098475567335893063776311989770047677056022505833987901105919864947282346902552576 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) + ((q11EdgeS002G000082P00LogUp - q11EdgeS002G000082P00LogDown) / q11EdgeS002G000082P00LogDown)) + ((q11EdgeS002G000082P00LogK : Rat) * L2.hi))) = N3.frac (1684604659932) 1099511627776 := root129_rup_cert (1684604659932 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G000082P00LogPositive.lo = N3.frac (842302329965) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G000082P00LogPositive.hi = N3.frac (421151164983) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1684604659930 : Int) * 549755813888 = (842302329965 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) + ((q11EdgeS002G000082P00LogK : Rat) * L2.lo))) = q11EdgeS002G000082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1684604659932 : Int) * 274877906944 = (421151164983 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082P00LogY * q11EdgeS002G000082P00LogP6) / ((1 : Rat) - (q11EdgeS002G000082P00LogY ^ 2))))) + ((q11EdgeS002G000082P00LogUp - q11EdgeS002G000082P00LogDown) / q11EdgeS002G000082P00LogDown)) + ((q11EdgeS002G000082P00LogK : Rat) * L2.hi))) = q11EdgeS002G000082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G000082P00LogValue : QI := ⟨((842302329965 : Rat) / 549755813888), ((421151164983 : Rat) / 274877906944)⟩
theorem q11EdgeS002G000082P00LogValue_exact : logI q11EdgeS002G000082P00LogArgument = q11EdgeS002G000082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P00LogArgument q11EdgeS002G000082P00LogK q11EdgeS002G000082P00LogPositive q11EdgeS002G000082P00LogValue q11EdgeS002G000082P00LogK_exact q11EdgeS002G000082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P00LogArgument = N3.frac (28463800657211932756134617250894704225761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (28463800657211932756134617250894704225761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28463800657211932756134617250894704225760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P00LogPositive.lo = N3.frac (842302329965) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G000082P00LogPositive.hi = N3.frac (421151164983) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G000082P00LogValue.lo = N3.frac (842302329965) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G000082P00LogValue.hi = N3.frac (421151164983) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (842302329965 : Int) * 549755813888 = (842302329965 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G000082P00LogPositive.lo = q11EdgeS002G000082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421151164983 : Int) * 274877906944 = (421151164983 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G000082P00LogPositive.hi = q11EdgeS002G000082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P00AtanMagnitude : Rat := ((168349256732341420431 : Rat) / 11060217668750000000)
def q11EdgeS002G000082P00AtanReduced : Rat := ((11060217668750000000 : Rat) / 168349256732341420431)
def q11EdgeS002G000082P00AtanRatio : Rat := ((11060217668750000000 : Rat) / 168349256732341420431)
def q11EdgeS002G000082P00AtanDown : Rat := ((18058942119 : Rat) / 274877906944)
def q11EdgeS002G000082P00AtanUp : Rat := ((72235768477 : Rat) / 1099511627776)
def q11EdgeS002G000082P00AtanIndex : Nat := 0
theorem q11EdgeS002G000082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P00AtanArgument = q11EdgeS002G000082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P00AtanArgument = N3.frac (168349256732341420431) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (168349256732341420431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168349256732341420431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P00AtanMagnitude = N3.frac (168349256732341420431) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168349256732341420431 : Int) * 11060217668750000000 = (168349256732341420431 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082P00AtanArgument = q11EdgeS002G000082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P00AtanMagnitude = q11EdgeS002G000082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P00AtanMagnitude = N3.frac (168349256732341420431) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (168349256732341420431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157289039063591420430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (168349256732341420431 : Int) = (11060217668750000000 : Int) * 1 * (168349256732341420431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P00AtanMagnitude) = N3.frac (11060217668750000000) (168349256732341420431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P00AtanReduced = N3.frac (11060217668750000000) (168349256732341420431) := rfl
  have hInt14 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 168349256732341420431 = (11060217668750000000 : Int) * 168349256732341420431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P00AtanMagnitude) = q11EdgeS002G000082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P00AtanIndex_exact : atIdx q11EdgeS002G000082P00AtanReduced = q11EdgeS002G000082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P00AtanReduced = N3.frac (11060217668750000000) (168349256732341420431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (168349256732341420431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168349256732341420430 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 168349256732341420431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79867515382341420430 rfl
  have hBridge13 : q11EdgeS002G000082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P00AtanIndex]
theorem q11EdgeS002G000082P00AtanRatio_exact : (q11EdgeS002G000082P00AtanReduced - (q11EdgeS002G000082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P00AtanReduced * ((q11EdgeS002G000082P00AtanIndex : Rat) / 4)) = q11EdgeS002G000082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P00AtanReduced = N3.frac (11060217668750000000) (168349256732341420431) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 168349256732341420431) * (168349256732341420431 : Int) = (11060217668750000000 : Int) * 168349256732341420431 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P00AtanReduced - ((q11EdgeS002G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (168349256732341420431) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 168349256732341420431 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P00AtanReduced * ((q11EdgeS002G000082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P00AtanReduced * ((q11EdgeS002G000082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (168349256732341420431 : Int) = (11060217668750000000 : Int) * 168349256732341420431 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P00AtanReduced - ((q11EdgeS002G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P00AtanReduced * ((q11EdgeS002G000082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (168349256732341420431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P00AtanRatio = N3.frac (11060217668750000000) (168349256732341420431) := rfl
  have hInt35 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (168349256732341420431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 168349256732341420431 = (11060217668750000000 : Int) * 168349256732341420431 := rfl
  have hBridge38 : ((q11EdgeS002G000082P00AtanReduced - ((q11EdgeS002G000082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P00AtanReduced * ((q11EdgeS002G000082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P00AtanDown_exact : rdn q11EdgeS002G000082P00AtanRatio = q11EdgeS002G000082P00AtanDown := by
  have hBridge1 : q11EdgeS002G000082P00AtanRatio = N3.frac (11060217668750000000) (168349256732341420431) := rfl
  have hInt2 : 0 < (168349256732341420431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72235768476 : Int) * 168349256732341420431 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100089319561307866844 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((72235768476 : Int)+1) * 168349256732341420431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68259937171033553586 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P00AtanRatio) = N3.frac (72235768476) 1099511627776 := root129_rdn_cert (72235768476 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72235768476 : Int) * 274877906944 = (18058942119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P00AtanRatio) = q11EdgeS002G000082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P00AtanUp_exact : rup q11EdgeS002G000082P00AtanRatio = q11EdgeS002G000082P00AtanUp := by
  have hBridge1 : q11EdgeS002G000082P00AtanRatio = N3.frac (11060217668750000000) (168349256732341420431) := rfl
  have hInt2 : 0 < (168349256732341420431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72235768477 : Int)-1) * 168349256732341420431 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100089319561307866843 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (72235768477 : Int) * 168349256732341420431 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68259937171033553587 rfl
  have hBridge5 : (rup q11EdgeS002G000082P00AtanRatio) = N3.frac (72235768477) 1099511627776 := root129_rup_cert (72235768477 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P00AtanUp = N3.frac (72235768477) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72235768477 : Int) * 1099511627776 = (72235768477 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P00AtanRatio) = q11EdgeS002G000082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P00AtanH0 : Rat := ((946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917 : Rat) / (385 * 2 ^ 380))
def q11EdgeS002G000082P00AtanH1 : Rat := ((12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS002G000082P00AtanH2 : Rat := ((33112595272806448691948420715066015408634929081640343277898121397757037 : Rat) / (385 * 2 ^ 228))
def q11EdgeS002G000082P00AtanH3 : Rat := ((62588822648859897395696457524440601144929023015 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G000082P00AtanH4 : Rat := ((828201372470941027719047 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G000082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P00AtanP1 : Rat := ((326125390457392210161 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G000082P00AtanP2 : Rat := ((106357770300986526052643809495964391645921 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G000082P00AtanP3 : Rat := ((34685969367586863819427816252857249714292520539273610730403281 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G000082P00AtanP4 : Rat := ((11311975303397411512605085229830024063697211513005758376090799286886512215435938241 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G000082P00AtanP5 : Rat := ((3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G000082P00AtanP6 : Rat := ((1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G000082P00AtanH6_exact : hsum (-q11EdgeS002G000082P00AtanDown ^ 2) 6 0 = q11EdgeS002G000082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge8 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (-326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P00AtanH5_exact : hsum (-q11EdgeS002G000082P00AtanDown ^ 2) 5 1 = q11EdgeS002G000082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge8 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (-326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-326125390457392210161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH6)) = q11EdgeS002G000082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P00AtanDown ^ 2) 5 0 q11EdgeS002G000082P00AtanH6 q11EdgeS002G000082P00AtanH5 q11EdgeS002G000082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb1e64d3e1126cb6 : q11EdgeS002G000082P00AtanH4 = N3.frac (828201372470941027719047) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanH4_exact : hsum (-q11EdgeS002G000082P00AtanDown ^ 2) 4 2 = q11EdgeS002G000082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge8 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (-326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P00AtanH4 = N3.frac (828201372470941027719047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bb1e64d3e1126cb6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-326125390457392210161 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-326125390457392210161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH5) = N3.frac (-326125390457392210161) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-326125390457392210161 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (828201372470941027719047 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH5)) = N3.frac (828201372470941027719047) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (828201372470941027719047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (828201372470941027719047 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH5)) = q11EdgeS002G000082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P00AtanDown ^ 2) 4 1 q11EdgeS002G000082P00AtanH5 q11EdgeS002G000082P00AtanH4 q11EdgeS002G000082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e715b45d461c1991 : q11EdgeS002G000082P00AtanH3 = N3.frac (62588822648859897395696457524440601144929023015) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanH3_exact : hsum (-q11EdgeS002G000082P00AtanDown ^ 2) 3 3 = q11EdgeS002G000082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge8 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (-326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P00AtanH3 = N3.frac (62588822648859897395696457524440601144929023015) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e715b45d461c1991
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P00AtanH4 = N3.frac (828201372470941027719047) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bb1e64d3e1126cb6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-326125390457392210161 : Int) * (828201372470941027719047 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-30010832886048195838303590191026407987404063 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH4) = N3.frac (-30010832886048195838303590191026407987404063) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-30010832886048195838303590191026407987404063 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62588822648859897395696457524440601144929023015 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH4)) = N3.frac (62588822648859897395696457524440601144929023015) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62588822648859897395696457524440601144929023015 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62588822648859897395696457524440601144929023015 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH4)) = q11EdgeS002G000082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P00AtanDown ^ 2) 3 2 q11EdgeS002G000082P00AtanH4 q11EdgeS002G000082P00AtanH3 q11EdgeS002G000082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ed55d4aa3a5a4e30 : q11EdgeS002G000082P00AtanH2 = N3.frac (33112595272806448691948420715066015408634929081640343277898121397757037) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanH2_exact : hsum (-q11EdgeS002G000082P00AtanDown ^ 2) 2 4 = q11EdgeS002G000082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge8 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (-326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P00AtanH2 = N3.frac (33112595272806448691948420715066015408634929081640343277898121397757037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ed55d4aa3a5a4e30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P00AtanH3 = N3.frac (62588822648859897395696457524440601144929023015) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e715b45d461c1991
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-326125390457392210161 : Int) * (62588822648859897395696457524440601144929023015 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-20411804224627907016268374428433916257206569385928403764305285855415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH3) = N3.frac (-20411804224627907016268374428433916257206569385928403764305285855415) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-20411804224627907016268374428433916257206569385928403764305285855415 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33112595272806448691948420715066015408634929081640343277898121397757037 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH3)) = N3.frac (33112595272806448691948420715066015408634929081640343277898121397757037) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33112595272806448691948420715066015408634929081640343277898121397757037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33112595272806448691948420715066015408634929081640343277898121397757037 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH3)) = q11EdgeS002G000082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P00AtanDown ^ 2) 2 3 q11EdgeS002G000082P00AtanH3 q11EdgeS002G000082P00AtanH2 q11EdgeS002G000082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7092a82fddd39cce : q11EdgeS002G000082P00AtanH1 = N3.frac (12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanH1_exact : hsum (-q11EdgeS002G000082P00AtanDown ^ 2) 1 5 = q11EdgeS002G000082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge8 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (-326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P00AtanH1 = N3.frac (12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7092a82fddd39cce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P00AtanH2 = N3.frac (33112595272806448691948420715066015408634929081640343277898121397757037) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ed55d4aa3a5a4e30
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-326125390457392210161 : Int) * (33112595272806448691948420715066015408634929081640343277898121397757037 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-10798858062401602610172290873968718747164596433147510567873373840291419985579407741520652957 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH2) = N3.frac (-10798858062401602610172290873968718747164596433147510567873373840291419985579407741520652957) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-10798858062401602610172290873968718747164596433147510567873373840291419985579407741520652957 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH2)) = N3.frac (12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH2)) = q11EdgeS002G000082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P00AtanDown ^ 2) 1 4 q11EdgeS002G000082P00AtanH2 q11EdgeS002G000082P00AtanH1 q11EdgeS002G000082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c04de8ab886eab6 : q11EdgeS002G000082P00AtanH0 = N3.frac (946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanH0_exact : hsum (-q11EdgeS002G000082P00AtanDown ^ 2) 0 6 = q11EdgeS002G000082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge8 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (-326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P00AtanH0 = N3.frac (946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4c04de8ab886eab6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P00AtanH1 = N3.frac (12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7092a82fddd39cce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-326125390457392210161 : Int) * (12515745040033229483583108567979863315835551515682724772215005046502114546585415886865165877289 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-1360567412682002287988470712507787043152895936963276210259258207017518894679070893012929955802729139375032074977843 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH1) = N3.frac (-1360567412682002287988470712507787043152895936963276210259258207017518894679070893012929955802729139375032074977843) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-1360567412682002287988470712507787043152895936963276210259258207017518894679070893012929955802729139375032074977843 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH1)) = N3.frac (946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P00AtanDown ^ 2)) * q11EdgeS002G000082P00AtanH1)) = q11EdgeS002G000082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P00AtanDown ^ 2) 0 5 q11EdgeS002G000082P00AtanH1 q11EdgeS002G000082P00AtanH0 q11EdgeS002G000082P00AtanH1_exact hBridge33
theorem q11EdgeS002G000082P00AtanP0_exact : (q11EdgeS002G000082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_71d57fdef44fe574 : q11EdgeS002G000082P00AtanP1 = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanP1_exact : (q11EdgeS002G000082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P00AtanP1 = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_71d57fdef44fe574
  have hBridge2 : q11EdgeS002G000082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge10 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (326125390457392210161 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P00AtanP0 * (q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (326125390457392210161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (326125390457392210161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P00AtanP0 * (q11EdgeS002G000082P00AtanDown ^ 2)) = q11EdgeS002G000082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00AtanDown ^ 2) 0 q11EdgeS002G000082P00AtanP0 q11EdgeS002G000082P00AtanP1 q11EdgeS002G000082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e4521e45eec75176 : q11EdgeS002G000082P00AtanP2 = N3.frac (106357770300986526052643809495964391645921) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanP2_exact : (q11EdgeS002G000082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P00AtanP2 = N3.frac (106357770300986526052643809495964391645921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e4521e45eec75176
  have hBridge2 : q11EdgeS002G000082P00AtanP1 = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_71d57fdef44fe574
  have hBridge3 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge10 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (326125390457392210161 : Int) * (326125390457392210161 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (106357770300986526052643809495964391645921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P00AtanP1 * (q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (106357770300986526052643809495964391645921) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106357770300986526052643809495964391645921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (106357770300986526052643809495964391645921 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P00AtanP1 * (q11EdgeS002G000082P00AtanDown ^ 2)) = q11EdgeS002G000082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00AtanDown ^ 2) 1 q11EdgeS002G000082P00AtanP1 q11EdgeS002G000082P00AtanP2 q11EdgeS002G000082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_25f9ac452273ff15 : q11EdgeS002G000082P00AtanP3 = N3.frac (34685969367586863819427816252857249714292520539273610730403281) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanP3_exact : (q11EdgeS002G000082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P00AtanP3 = N3.frac (34685969367586863819427816252857249714292520539273610730403281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_25f9ac452273ff15
  have hBridge2 : q11EdgeS002G000082P00AtanP2 = N3.frac (106357770300986526052643809495964391645921) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e4521e45eec75176
  have hBridge3 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge10 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106357770300986526052643809495964391645921 : Int) * (326125390457392210161 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (34685969367586863819427816252857249714292520539273610730403281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P00AtanP2 * (q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (34685969367586863819427816252857249714292520539273610730403281) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34685969367586863819427816252857249714292520539273610730403281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (34685969367586863819427816252857249714292520539273610730403281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P00AtanP2 * (q11EdgeS002G000082P00AtanDown ^ 2)) = q11EdgeS002G000082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00AtanDown ^ 2) 2 q11EdgeS002G000082P00AtanP2 q11EdgeS002G000082P00AtanP3 q11EdgeS002G000082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_508a7801e869a748 : q11EdgeS002G000082P00AtanP4 = N3.frac (11311975303397411512605085229830024063697211513005758376090799286886512215435938241) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanP4_exact : (q11EdgeS002G000082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P00AtanP4 = N3.frac (11311975303397411512605085229830024063697211513005758376090799286886512215435938241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_508a7801e869a748
  have hBridge2 : q11EdgeS002G000082P00AtanP3 = N3.frac (34685969367586863819427816252857249714292520539273610730403281) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_25f9ac452273ff15
  have hBridge3 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge10 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34685969367586863819427816252857249714292520539273610730403281 : Int) * (326125390457392210161 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (11311975303397411512605085229830024063697211513005758376090799286886512215435938241 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P00AtanP3 * (q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (11311975303397411512605085229830024063697211513005758376090799286886512215435938241) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11311975303397411512605085229830024063697211513005758376090799286886512215435938241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (11311975303397411512605085229830024063697211513005758376090799286886512215435938241 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P00AtanP3 * (q11EdgeS002G000082P00AtanDown ^ 2)) = q11EdgeS002G000082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00AtanDown ^ 2) 3 q11EdgeS002G000082P00AtanP3 q11EdgeS002G000082P00AtanP4 q11EdgeS002G000082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02aeb6908142e141 : q11EdgeS002G000082P00AtanP5 = N3.frac (3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanP5_exact : (q11EdgeS002G000082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P00AtanP5 = N3.frac (3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_02aeb6908142e141
  have hBridge2 : q11EdgeS002G000082P00AtanP4 = N3.frac (11311975303397411512605085229830024063697211513005758376090799286886512215435938241) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_508a7801e869a748
  have hBridge3 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge10 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11311975303397411512605085229830024063697211513005758376090799286886512215435938241 : Int) * (326125390457392210161 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P00AtanP4 * (q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P00AtanP4 * (q11EdgeS002G000082P00AtanDown ^ 2)) = q11EdgeS002G000082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00AtanDown ^ 2) 4 q11EdgeS002G000082P00AtanP4 q11EdgeS002G000082P00AtanP5 q11EdgeS002G000082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_87abeeca4c93c7dc : q11EdgeS002G000082P00AtanP6 = N3.frac (1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanP6_exact : (q11EdgeS002G000082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P00AtanP6 = N3.frac (1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_87abeeca4c93c7dc
  have hBridge2 : q11EdgeS002G000082P00AtanP5 = N3.frac (3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_02aeb6908142e141
  have hBridge3 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (18058942119 : Int) * (18058942119 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (326125390457392210161 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P00AtanDown ^ 2) = (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanDown) := pow_two q11EdgeS002G000082P00AtanDown
  have hBridge10 : (q11EdgeS002G000082P00AtanDown ^ 2) = N3.frac (326125390457392210161) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3689122362664858539846413920438422275522369299441775241674777212807694627044873905461007362159688666801 : Int) * (326125390457392210161 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P00AtanP5 * (q11EdgeS002G000082P00AtanDown ^ 2)) = N3.frac (1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P00AtanP5 * (q11EdgeS002G000082P00AtanDown ^ 2)) = q11EdgeS002G000082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P00AtanDown ^ 2) 5 q11EdgeS002G000082P00AtanP5 q11EdgeS002G000082P00AtanP6 q11EdgeS002G000082P00AtanP5_exact hBridge19
def q11EdgeS002G000082P00AtanSeries : QI := ⟨((16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Rat) / (5005 * 2 ^ 494)), ((16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G000082P00AtanShifted : QI := ⟨((16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Rat) / (5005 * 2 ^ 494)), ((16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS002G000082P00AtanPositive : QI := ⟨((7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757 : Rat) / (95462799072265625 * 2 ^ 494)), ((7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS002G000082P00AtanValue : QI := ⟨((1654976718197 : Rat) / 1099511627776), ((1654976718199 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_534ef31818fb1faf : q11EdgeS002G000082P00AtanSeries.lo = N3.frac (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5474bf3cb347dc68 : q11EdgeS002G000082P00AtanSeries.hi = N3.frac (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanSeries_exact : atser q11EdgeS002G000082P00AtanRatio = q11EdgeS002G000082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P00AtanRatio q11EdgeS002G000082P00AtanDown q11EdgeS002G000082P00AtanUp q11EdgeS002G000082P00AtanH0 q11EdgeS002G000082P00AtanP6 q11EdgeS002G000082P00AtanSeries
    q11EdgeS002G000082P00AtanDown_exact q11EdgeS002G000082P00AtanUp_exact q11EdgeS002G000082P00AtanH0_exact q11EdgeS002G000082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P00AtanDown = N3.frac (18058942119) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G000082P00AtanUp = N3.frac (72235768477) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P00AtanH0 = N3.frac (946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4c04de8ab886eab6
  have hBridge7 : q11EdgeS002G000082P00AtanP6 = N3.frac (1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_87abeeca4c93c7dc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (18058942119 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18058942119 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (18058942119 : Int) * (946750206688060153757475931697197920141578330258611534237246551832645161231972559444142851802365553467534453941779917 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (17097307183730965005096498214055294674323947351444931998096222293478072341353615183198062574266514357349604449372874916939624123 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanH0) = N3.frac (17097307183730965005096498214055294674323947351444931998096222293478072341353615183198062574266514357349604449372874916939624123) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (18058942119 : Int) * (1203116470969174261615892117171175984148786916209467117650457773013058669779304931650513635521565633722768734917772895564961 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (21727010711647861823745959154542633112905804403891269557483380196696466748695602264727876880504216155659035076302914945394662503492359 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanP6) = N3.frac (21727010711647861823745959154542633112905804403891269557483380196696466748695602264727876880504216155659035076302914945394662503492359) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21727010711647861823745959154542633112905804403891269557483380196696466748695602264727876880504216155659035076302914945394662503492359 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (21727010711647861823745959154542633112905804403891269557483380196696466748695602264727876880504216155659035076302914945394662503492359 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanP6) / (13 : Rat)) = N3.frac (21727010711647861823745959154542633112905804403891269557483380196696466748695602264727876880504216155659035076302914945394662503492359) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((17097307183730965005096498214055294674323947351444931998096222293478072341353615183198062574266514357349604449372874916939624123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (21727010711647861823745959154542633112905804403891269557483380196696466748695602264727876880504216155659035076302914945394662503492359 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanH0) - ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanP6) / (13 : Rat))) = N3.frac (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((17097307183730965005096498214055294674323947351444931998096222293478072341353615183198062574266514357349604449372874916939624123 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (21727010711647861823745959154542633112905804403891269557483380196696466748695602264727876880504216155659035076302914945394662503492359 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16793868081489731735540066918742663713084048625517204048248841064990519085000595246341564104212316430292429826660842822564857905486284031954524174988679 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanH0) + ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanP6) / (13 : Rat))) = N3.frac (16793868081489731735540066918742663713084048625517204048248841064990519085000595246341564104212316430292429826660842822564857905486284031954524174988679) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((72235768477 : Int) * 274877906944 - (18058942119 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G000082P00AtanUp - q11EdgeS002G000082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((16793868081489731735540066918742663713084048625517204048248841064990519085000595246341564104212316430292429826660842822564857905486284031954524174988679 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanH0) + ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P00AtanUp - q11EdgeS002G000082P00AtanDown)) = N3.frac (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P00AtanSeries.lo = N3.frac (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_534ef31818fb1faf
  have hBridge52 : q11EdgeS002G000082P00AtanSeries.hi = N3.frac (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5474bf3cb347dc68
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanH0) - ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanP6) / (13 : Rat))) = q11EdgeS002G000082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanH0) + ((q11EdgeS002G000082P00AtanDown * q11EdgeS002G000082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P00AtanUp - q11EdgeS002G000082P00AtanDown)) = q11EdgeS002G000082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1802e9c3bfed5780 : q11EdgeS002G000082P00AtanShifted.lo = N3.frac (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_52f319c524665964 : q11EdgeS002G000082P00AtanShifted.hi = N3.frac (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanShifted_exact : atanS q11EdgeS002G000082P00AtanReduced = q11EdgeS002G000082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P00AtanReduced q11EdgeS002G000082P00AtanRatio q11EdgeS002G000082P00AtanIndex q11EdgeS002G000082P00AtanSeries q11EdgeS002G000082P00AtanShifted
    q11EdgeS002G000082P00AtanIndex_exact q11EdgeS002G000082P00AtanRatio_exact q11EdgeS002G000082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P00AtanSeries.lo = N3.frac (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_534ef31818fb1faf
  have hBridge5 : q11EdgeS002G000082P00AtanSeries.hi = N3.frac (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5474bf3cb347dc68
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P00AtanSeries.lo) = N3.frac (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P00AtanSeries.hi) = N3.frac (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P00AtanShifted.lo = N3.frac (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1802e9c3bfed5780
  have hBridge17 : q11EdgeS002G000082P00AtanShifted.hi = N3.frac (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_52f319c524665964
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P00AtanSeries.lo) = q11EdgeS002G000082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P00AtanSeries.hi) = q11EdgeS002G000082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3257406ef54646ee : q11EdgeS002G000082P00AtanPositive.lo = N3.frac (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4af2edf0775d951 : q11EdgeS002G000082P00AtanPositive.hi = N3.frac (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P00AtanPositive_exact : atanP q11EdgeS002G000082P00AtanMagnitude = q11EdgeS002G000082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P00AtanMagnitude q11EdgeS002G000082P00AtanReduced q11EdgeS002G000082P00AtanShifted q11EdgeS002G000082P00AtanPositive
    q11EdgeS002G000082P00AtanReduced_exact q11EdgeS002G000082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P00AtanMagnitude = N3.frac (168349256732341420431) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (168349256732341420431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157289039063591420430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P00AtanShifted.lo = N3.frac (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1802e9c3bfed5780
  have hBridge24 : q11EdgeS002G000082P00AtanShifted.hi = N3.frac (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_52f319c524665964
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (16793868081722552715706435717923423115226734237961362448904202786059886025602137623110047727012161947657062571981266273485777087601953835548202021598599 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P00AtanShifted.hi) = N3.frac (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (16793868081489715005741818949889059428695499627689707110779450068712959822797843790062167608598572589827231838414402965107849152241776078064396485872249 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P00AtanShifted.lo) = N3.frac (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P00AtanPositive.lo = N3.frac (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3257406ef54646ee
  have hBridge46 : q11EdgeS002G000082P00AtanPositive.hi = N3.frac (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4af2edf0775d951
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P00AtanShifted.hi) = q11EdgeS002G000082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P00AtanShifted.lo) = q11EdgeS002G000082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P00AtanValue_exact : atanI q11EdgeS002G000082P00AtanArgument = q11EdgeS002G000082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P00AtanArgument q11EdgeS002G000082P00AtanMagnitude q11EdgeS002G000082P00AtanPositive q11EdgeS002G000082P00AtanValue
    q11EdgeS002G000082P00AtanMagnitude_exact q11EdgeS002G000082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P00AtanArgument = N3.frac (168349256732341420431) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (168349256732341420431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168349256732341420431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P00AtanPositive.lo = N3.frac (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3257406ef54646ee
  have hBridge10 : q11EdgeS002G000082P00AtanPositive.hi = N3.frac (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4af2edf0775d951
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1654976718197 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1484107447540532277062914828047627287701268868973775522443347902124409386552325441665887043566483848275709297349629464617518785451054694762420540205709442032894738432 rfl
  have hInt13 : (7349267991699535943914876358546485266914756073496524519665671800969563497142665427763418091212374244564649138798889900928553096193028673357277226293926650200779212757 : Int) * 1099511627776 < ((1654976718197 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3398502394438074322332364589175746887383647913538155918197302280039648598695464223553529220756259062866457512107445581504892814009832138974448938194290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P00AtanPositive.lo) = N3.frac (1654976718197) 1099511627776 := root129_rdn_cert (1654976718197 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1654976718199 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1484458323681516996580733543534968413028681390265548561524079062797225617275786225566669316316545107675828359041881453549127304426160603010931646838469607343075098623 rfl
  have hInt17 : (7349267991703976970816971459758986860216969947127434621325031029912086193797549698133922373875688795571521495037474122312151044485922907792826371078003812335772153899 : Int) * 1099511627776 ≤ (1654976718199 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3398151518297089602814545873688405762056235392246382879116571119366832367972003439652746948006197803466338450415193592573284295034726230725937831561530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS002G000082P00AtanPositive.hi) = N3.frac (1654976718199) 1099511627776 := root129_rup_cert (1654976718199 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P00AtanValue.lo = N3.frac (1654976718197) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082P00AtanValue.hi = N3.frac (1654976718199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654976718197 : Int) * 1099511627776 = (1654976718197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P00AtanPositive.lo) = q11EdgeS002G000082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654976718199 : Int) * 1099511627776 = (1654976718199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P00AtanPositive.hi) = q11EdgeS002G000082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P00 : EV := ⟨⟨((-318738192459 : Rat) / 1099511627776), ((-39842274057 : Rat) / 137438953472)⟩, ⟨((842302329965 : Rat) / 1099511627776), ((421151164983 : Rat) / 549755813888)⟩, ⟨((1654976718197 : Rat) / 1099511627776), ((1654976718199 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G000082P00AtU_exact : edge q11EdgeS002G000082P00U q11EdgeS002G000082Y = q11EdgeS002G000082P00 := by
  refine q11Edge082_exact q11EdgeS002G000082P00U q11EdgeS002G000082Y q11EdgeS002G000082P00LogArgument q11EdgeS002G000082P00AtanArgument q11EdgeS002G000082P00LogValue q11EdgeS002G000082P00AtanValue q11EdgeS002G000082P00
    q11EdgeS002G000082P00LogArgument_exact q11EdgeS002G000082P00AtanArgument_exact q11EdgeS002G000082P00LogValue_exact q11EdgeS002G000082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P00U = N3.frac (168349256732341420431) (78423583877207845000) := rfl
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
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (168349256732341420431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168349256732341420431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P00LogValue.lo = N3.frac (842302329965) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G000082P00LogValue.hi = N3.frac (421151164983) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (842302329965 : Int) * (1099511627776 : Int) = (842302329965 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.lo) = N3.frac (842302329965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (421151164983 : Int) * (549755813888 : Int) = (421151164983 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.hi) = N3.frac (421151164983) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P00AtanValue.lo = N3.frac (1654976718197) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082P00AtanValue.hi = N3.frac (1654976718199) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((842302329965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-257209297811 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.lo) - (1 : Rat)) = N3.frac (-257209297811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (168349256732341420431 : Int) * (-257209297811 : Int) * (86227642364856466961827102720000 : Int) = (-43300994111129301122967838976541 : Int) * 78423583877207845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.lo) - (1 : Rat))) = N3.frac (-43300994111129301122967838976541) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1654976718197 : Int) * (1077845529560705837022838784 : Int) = (228805034249654363040546875 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P00AtanValue.lo) = N3.frac (228805034249654363040546875) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86227642364856466961827102720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-43300994111129301122967838976541 : Int) * 1077845529560705837022838784 + (228805034249654363040546875 : Int) * 86227642364856466961827102720000) * (86227642364856466961827102720000 : Int) = (-24996591371156952079724088976541 : Int) * 86227642364856466961827102720000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P00AtanValue.lo)) = N3.frac (-24996591371156952079724088976541) (86227642364856466961827102720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((421151164983 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128604648905 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.hi) - (1 : Rat)) = N3.frac (-128604648905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8622764236485646696182710272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (168349256732341420431 : Int) * (-128604648905 : Int) * (8622764236485646696182710272000 : Int) = (-4330099411096095186623549755611 : Int) * 78423583877207845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.hi) - (1 : Rat))) = N3.frac (-4330099411096095186623549755611) (8622764236485646696182710272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (1654976718199 : Int) * (1077845529560705837022838784 : Int) = (228805034249930868482265625 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P00AtanValue.hi) = N3.frac (228805034249930868482265625) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8622764236485646696182710272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8622764236485646696182710272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4330099411096095186623549755611 : Int) * 1077845529560705837022838784 + (228805034249930868482265625 : Int) * 8622764236485646696182710272000) * (8622764236485646696182710272000 : Int) = (-2499659137096648238765424755611 : Int) * 8622764236485646696182710272000 * 1077845529560705837022838784 := rfl
  have hBridge77 : ((q11EdgeS002G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P00AtanValue.hi)) = N3.frac (-2499659137096648238765424755611) (8622764236485646696182710272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86227642364856466961827102720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-318738192459 : Int) * 86227642364856466961827102720000 ≤ (-24996591371156952079724088976541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23146306833360477494469600477184 rfl
  have hInt80 : (-24996591371156952079724088976541 : Int) * 1099511627776 < ((-318738192459 : Int)+1) * 86227642364856466961827102720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63081335531495989467357502242815 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P00AtanValue.lo))) = N3.frac (-318738192459) 1099511627776 := root129_rdn_cert (-318738192459 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8622764236485646696182710272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-318738192456 : Int)-1) * 8622764236485646696182710272000 < (-2499659137096648238765424755611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6011466327335236242709218852863 rfl
  have hInt84 : (-2499659137096648238765424755611 : Int) * 1099511627776 ≤ (-318738192456 : Int) * 8622764236485646696182710272000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2611297909150410453473491419136 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P00AtanValue.hi))) = N3.frac (-318738192456) 1099511627776 := root129_rup_cert (-318738192456 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P00.g.lo = N3.frac (-318738192459) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-318738192459 : Int) * 1099511627776 = (-318738192459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P00AtanValue.lo))) = q11EdgeS002G000082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P00.g.hi = N3.frac (-39842274057) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-318738192456 : Int) * 137438953472 = (-39842274057 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P00AtanValue.hi))) = q11EdgeS002G000082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P00.l.lo = N3.frac (842302329965) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842302329965 : Int) * 1099511627776 = (842302329965 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.lo) = q11EdgeS002G000082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P00.l.hi = N3.frac (421151164983) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (421151164983 : Int) * 549755813888 = (421151164983 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P00LogValue.hi) = q11EdgeS002G000082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P00.a.lo = N3.frac (1654976718197) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654976718197 : Int) * 1099511627776 = (1654976718197 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082P00AtanValue.lo = q11EdgeS002G000082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P00.a.hi = N3.frac (1654976718199) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654976718199 : Int) * 1099511627776 = (1654976718199 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G000082P00AtanValue.hi = q11EdgeS002G000082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P00_exact : edge (q11EdgeS002G000082X - pinnedEdge 0) q11EdgeS002G000082Y = q11EdgeS002G000082P00 := by
  rw [q11EdgeS002G000082P00U_exact]
  exact q11EdgeS002G000082P00AtU_exact

end Li2Lean.P0.Q11Data
end
