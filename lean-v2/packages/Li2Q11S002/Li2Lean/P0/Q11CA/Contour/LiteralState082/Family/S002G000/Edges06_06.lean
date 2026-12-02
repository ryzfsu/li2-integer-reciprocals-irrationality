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
def q11EdgeS002G000082P06U : Rat := ((109531568824435536681 : Rat) / 78423583877207845000)
def q11EdgeS002G000082P06LogArgument : Rat := ((12119492984022188459603408258488496495761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082P06AtanArgument : Rat := ((109531568824435536681 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082P06U_exact : q11EdgeS002G000082X - pinnedEdge 6 = q11EdgeS002G000082P06U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (32 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (109531568824435536681 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 6) = N3.frac (109531568824435536681) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P06U = N3.frac (109531568824435536681) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (109531568824435536681 : Int) * 78423583877207845000 = (109531568824435536681 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 6) = q11EdgeS002G000082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P06LogArgument_exact : q11EdgeS002G000082P06U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P06LogArgument := by
  have hBridge1 : q11EdgeS002G000082P06U = N3.frac (109531568824435536681) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (109531568824435536681 : Int) * (109531568824435536681 : Int) * (6150258508145454250710873329544025000000 : Int) = (11997164569142058774876845758488496495761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082P06U * q11EdgeS002G000082P06U) = N3.frac (11997164569142058774876845758488496495761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06U ^ 2) = (q11EdgeS002G000082P06U * q11EdgeS002G000082P06U) := pow_two q11EdgeS002G000082P06U
  have hBridge8 : (q11EdgeS002G000082P06U ^ 2) = N3.frac (11997164569142058774876845758488496495761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((11997164569142058774876845758488496495761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (12119492984022188459603408258488496495761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P06U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (12119492984022188459603408258488496495761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P06LogArgument = N3.frac (12119492984022188459603408258488496495761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12119492984022188459603408258488496495761 : Int) * 6150258508145454250710873329544025000000 = (12119492984022188459603408258488496495761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082P06U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P06AtanArgument_exact : q11EdgeS002G000082P06U / q11EdgeS002G000082Y = q11EdgeS002G000082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P06U = N3.frac (109531568824435536681) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (109531568824435536681 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (109531568824435536681 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P06U / q11EdgeS002G000082Y) = N3.frac (109531568824435536681) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P06AtanArgument = N3.frac (109531568824435536681) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (109531568824435536681 : Int) * 11060217668750000000 = (109531568824435536681 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082P06U / q11EdgeS002G000082Y) = q11EdgeS002G000082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P06LogK : Int := 1
def q11EdgeS002G000082P06LogDown : Rat := ((1083330354409 : Rat) / 1099511627776)
def q11EdgeS002G000082P06LogUp : Rat := ((541665177205 : Rat) / 549755813888)
def q11EdgeS002G000082P06LogY : Rat := ((-16181273367 : Rat) / 2182841982185)
theorem q11EdgeS002G000082P06LogK_exact : logRed q11EdgeS002G000082P06LogArgument = q11EdgeS002G000082P06LogK := by
  have hBridge1 : q11EdgeS002G000082P06LogArgument = N3.frac (12119492984022188459603408258488496495761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2282098355814055241548550991791531665841 : Int) * 12119492984022188459603408258488496495761 + (-4497026421817341721907119613489474097733 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P06LogArgument.num = (12119492984022188459603408258488496495761 : Int) ∧ q11EdgeS002G000082P06LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (2282098355814055241548550991791531665841) (-4497026421817341721907119613489474097733) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12119492984022188459603408258488496495761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12119492984022188459603408258488496495761 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12119492984022188459603408258488496495761 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6150258508145454250710873329544025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6150258508145454250710873329544025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6150258508145454250710873329544025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12300517016290908501421746659088050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12119492984022188459603408258488496495761 : Int) * 1 * (12300517016290908501421746659088050000000 : Int) = (12119492984022188459603408258488496495761 : Int) * 6150258508145454250710873329544025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P06LogArgument / pow2z (1 : Int)) = N3.frac (12119492984022188459603408258488496495761) (12300517016290908501421746659088050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12300517016290908501421746659088050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12300517016290908501421746659088049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12119492984022188459603408258488496495761 : Int) * 3 ≤ (4 : Int) * 12300517016290908501421746659088050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12843589113097068626876761860886710512717 rfl
  have hBridge42 : (q11EdgeS002G000082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12300517016290908501421746659088050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12300517016290908501421746659088049999999 rfl
  have hInt45 : (2 : Int) * 12300517016290908501421746659088050000000 ≤ (12119492984022188459603408258488496495761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11757444919484748375966731457289389487283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G000082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12119492984022188459603408258488496495761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G000082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G000082P06LogDown_exact : rdn (q11EdgeS002G000082P06LogArgument / pow2z q11EdgeS002G000082P06LogK) = q11EdgeS002G000082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogArgument = N3.frac (12119492984022188459603408258488496495761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12300517016290908501421746659088050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12119492984022188459603408258488496495761 : Int) * 1 * (12300517016290908501421746659088050000000 : Int) = (12119492984022188459603408258488496495761 : Int) * 6150258508145454250710873329544025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P06LogArgument / pow2z q11EdgeS002G000082P06LogK) = N3.frac (12119492984022188459603408258488496495761) (12300517016290908501421746659088050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12300517016290908501421746659088050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083330354409 : Int) * 12300517016290908501421746659088050000000 ≤ (12119492984022188459603408258488496495761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9682859430573545118499244188336543857536 rfl
  have hInt18 : (12119492984022188459603408258488496495761 : Int) * 1099511627776 < ((1083330354409 : Int)+1) * 12300517016290908501421746659088050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2617657585717363382922502470751506142463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P06LogArgument / pow2z q11EdgeS002G000082P06LogK)) = N3.frac (1083330354409) 1099511627776 := root129_rdn_cert (1083330354409 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P06LogDown = N3.frac (1083330354409) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083330354409 : Int) * 1099511627776 = (1083330354409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P06LogArgument / pow2z q11EdgeS002G000082P06LogK)) = q11EdgeS002G000082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P06LogUp_exact : rup (q11EdgeS002G000082P06LogArgument / pow2z q11EdgeS002G000082P06LogK) = q11EdgeS002G000082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G000082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogArgument = N3.frac (12119492984022188459603408258488496495761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12300517016290908501421746659088050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12119492984022188459603408258488496495761 : Int) * 1 * (12300517016290908501421746659088050000000 : Int) = (12119492984022188459603408258488496495761 : Int) * 6150258508145454250710873329544025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P06LogArgument / pow2z q11EdgeS002G000082P06LogK) = N3.frac (12119492984022188459603408258488496495761) (12300517016290908501421746659088050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12300517016290908501421746659088050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083330354410 : Int)-1) * 12300517016290908501421746659088050000000 < (12119492984022188459603408258488496495761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9682859430573545118499244188336543857535 rfl
  have hInt18 : (12119492984022188459603408258488496495761 : Int) * 1099511627776 ≤ (1083330354410 : Int) * 12300517016290908501421746659088050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2617657585717363382922502470751506142464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P06LogArgument / pow2z q11EdgeS002G000082P06LogK)) = N3.frac (1083330354410) 1099511627776 := root129_rup_cert (1083330354410 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P06LogUp = N3.frac (541665177205) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083330354410 : Int) * 549755813888 = (541665177205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P06LogArgument / pow2z q11EdgeS002G000082P06LogK)) = q11EdgeS002G000082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P06LogY_exact : logCoordinate q11EdgeS002G000082P06LogDown = q11EdgeS002G000082P06LogY := by
  have hBridge1 : q11EdgeS002G000082P06LogDown = N3.frac (1083330354409) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1083330354409 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-16181273367 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P06LogDown - (1 : Rat)) = N3.frac (-16181273367) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1083330354409 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2182841982185 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P06LogDown + (1 : Rat)) = N3.frac (2182841982185) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-16181273367 : Int) * 1099511627776 * (2182841982185 : Int) = (-16181273367 : Int) * 1099511627776 * (2182841982185 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P06LogDown - (1 : Rat)) / (q11EdgeS002G000082P06LogDown + (1 : Rat))) = N3.frac (-16181273367) (2182841982185) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P06LogDown = ((q11EdgeS002G000082P06LogDown - (1 : Rat)) / (q11EdgeS002G000082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P06LogDown = N3.frac (-16181273367) (2182841982185) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt23 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-16181273367 : Int) * 2182841982185 = (-16181273367 : Int) * 2182841982185 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P06LogDown = q11EdgeS002G000082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P06LogH0 : Rat := ((27016159979410078795270003331712489731263198695134277898225265145654358825884413682687789782548096874112655688978215157974724 : Rat) / 27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875)
def q11EdgeS002G000082P06LogH1 : Rat := ((5670030405004517591482443686704763905526565464446602896919381155471029216698182133433740326395137323 : Rat) / 17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625)
def q11EdgeS002G000082P06LogH2 : Rat := ((237998113793899617498764014564086210784971110142089135425273470480054912544 : Rat) / 1189943860268094765170045232331498974307184034680700890750936160968864046875)
def q11EdgeS002G000082P06LogH3 : Rat := ((249747091367274452651001451939353747448755634900247 : Rat) / 1748154919759518187783437529511865223613600464998125)
def q11EdgeS002G000082P06LogH4 : Rat := ((52415146813552736682766676 : Rat) / 471715112799744645880048275)
def q11EdgeS002G000082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P06LogP1 : Rat := ((261833607777583516689 : Rat) / 4764799119189339857374225)
def q11EdgeS002G000082P06LogP2 : Rat := ((68556838161825443441487259872432341522721 : Rat) / 22703310646227508932252435448206041865111694350625)
def q11EdgeS002G000082P06LogP3 : Rat := ((17950484273734672871609969479933854176346285530103072376190769 : Rat) / 108176714569826796833640475666499906755198548607336444613721469178987640625)
def q11EdgeS002G000082P06LogP4 : Rat := ((4700040058746725446779883253310481417803688770947848785580151558295692712959243841 : Rat) / 515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625)
def q11EdgeS002G000082P06LogP5 : Rat := ((1230628445280820700628516294123444371540036190842051065569109144626044157374902589945724356815043962449 : Rat) / 2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625)
def q11EdgeS002G000082P06LogP6 : Rat := ((322219885661595806184808754907404915645021559862279445809447358821069421709934518109309453051448471563278751404230680811361 : Rat) / 11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625)
theorem q11EdgeS002G000082P06LogH6_exact : hsum (q11EdgeS002G000082P06LogY ^ 2) 6 0 = q11EdgeS002G000082P06LogH6 := by
  have hBridge1 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt2 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge6 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge8 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P06LogH5_exact : hsum (q11EdgeS002G000082P06LogY ^ 2) 5 1 = q11EdgeS002G000082P06LogH5 := by
  have hBridge1 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt2 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge6 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge8 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261833607777583516689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4764799119189339857374225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH6)) = q11EdgeS002G000082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 5 0 q11EdgeS002G000082P06LogH6 q11EdgeS002G000082P06LogH5 q11EdgeS002G000082P06LogH6_exact hBridge32
theorem q11EdgeS002G000082P06LogH4_exact : hsum (q11EdgeS002G000082P06LogY ^ 2) 4 2 = q11EdgeS002G000082P06LogH4 := by
  have hBridge1 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt2 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge6 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge8 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogH4 = N3.frac (52415146813552736682766676) (471715112799744645880048275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52412790311082738431116475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261833607777583516689 : Int) * (1 : Int) * (52412790311082738431116475 : Int) = (261833607777583516689 : Int) * 4764799119189339857374225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH5) = N3.frac (261833607777583516689) (52412790311082738431116475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52412790311082738431116475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471715112799744645880048275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52412790311082738431116475 + (261833607777583516689 : Int) * 9) * (471715112799744645880048275 : Int) = (52415146813552736682766676 : Int) * 9 * 52412790311082738431116475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH5)) = N3.frac (52415146813552736682766676) (471715112799744645880048275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471715112799744645880048275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471715112799744645880048275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52415146813552736682766676 : Int) * 471715112799744645880048275 = (52415146813552736682766676 : Int) * 471715112799744645880048275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH5)) = q11EdgeS002G000082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 4 1 q11EdgeS002G000082P06LogH5 q11EdgeS002G000082P06LogH4 q11EdgeS002G000082P06LogH5_exact hBridge32
theorem q11EdgeS002G000082P06LogH3_exact : hsum (q11EdgeS002G000082P06LogY ^ 2) 3 3 = q11EdgeS002G000082P06LogH3 := by
  have hBridge1 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt2 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge6 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge8 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogH3 = N3.frac (249747091367274452651001451939353747448755634900247) (1748154919759518187783437529511865223613600464998125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P06LogH4 = N3.frac (52415146813552736682766676) (471715112799744645880048275) := rfl
  have hInt19 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471715112799744645880048275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249736417108502598254776789930266460516228637856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261833607777583516689 : Int) * (52415146813552736682766676 : Int) * (249736417108502598254776789930266460516228637856875 : Int) = (1524894110264913746380287012469561789571006196 : Int) * 4764799119189339857374225 * 471715112799744645880048275 := rfl
  have hBridge23 : ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH4) = N3.frac (1524894110264913746380287012469561789571006196) (249736417108502598254776789930266460516228637856875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249736417108502598254776789930266460516228637856875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1748154919759518187783437529511865223613600464998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249736417108502598254776789930266460516228637856875 + (1524894110264913746380287012469561789571006196 : Int) * 7) * (1748154919759518187783437529511865223613600464998125 : Int) = (249747091367274452651001451939353747448755634900247 : Int) * 7 * 249736417108502598254776789930266460516228637856875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH4)) = N3.frac (249747091367274452651001451939353747448755634900247) (1748154919759518187783437529511865223613600464998125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1748154919759518187783437529511865223613600464998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1748154919759518187783437529511865223613600464998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249747091367274452651001451939353747448755634900247 : Int) * 1748154919759518187783437529511865223613600464998125 = (249747091367274452651001451939353747448755634900247 : Int) * 1748154919759518187783437529511865223613600464998125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH4)) = q11EdgeS002G000082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 3 2 q11EdgeS002G000082P06LogH4 q11EdgeS002G000082P06LogH3 q11EdgeS002G000082P06LogH4_exact hBridge32
theorem q11EdgeS002G000082P06LogH2_exact : hsum (q11EdgeS002G000082P06LogY ^ 2) 2 4 = q11EdgeS002G000082P06LogH2 := by
  have hBridge1 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt2 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge6 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge8 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogH2 = N3.frac (237998113793899617498764014564086210784971110142089135425273470480054912544) (1189943860268094765170045232331498974307184034680700890750936160968864046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P06LogH3 = N3.frac (249747091367274452651001451939353747448755634900247) (1748154919759518187783437529511865223613600464998125) := rfl
  have hInt19 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1748154919759518187783437529511865223613600464998125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1189943860268094765170045232331498974307184034680700890750936160968864046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261833607777583516689 : Int) * (249747091367274452651001451939353747448755634900247 : Int) * (1189943860268094765170045232331498974307184034680700890750936160968864046875 : Int) = (9341740280664464754968097786415923534303205948957275086238286282103169 : Int) * 4764799119189339857374225 * 1748154919759518187783437529511865223613600464998125 := rfl
  have hBridge23 : ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH3) = N3.frac (9341740280664464754968097786415923534303205948957275086238286282103169) (1189943860268094765170045232331498974307184034680700890750936160968864046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1189943860268094765170045232331498974307184034680700890750936160968864046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1189943860268094765170045232331498974307184034680700890750936160968864046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1189943860268094765170045232331498974307184034680700890750936160968864046875 + (9341740280664464754968097786415923534303205948957275086238286282103169 : Int) * 5) * (1189943860268094765170045232331498974307184034680700890750936160968864046875 : Int) = (237998113793899617498764014564086210784971110142089135425273470480054912544 : Int) * 5 * 1189943860268094765170045232331498974307184034680700890750936160968864046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH3)) = N3.frac (237998113793899617498764014564086210784971110142089135425273470480054912544) (1189943860268094765170045232331498974307184034680700890750936160968864046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1189943860268094765170045232331498974307184034680700890750936160968864046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1189943860268094765170045232331498974307184034680700890750936160968864046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237998113793899617498764014564086210784971110142089135425273470480054912544 : Int) * 1189943860268094765170045232331498974307184034680700890750936160968864046875 = (237998113793899617498764014564086210784971110142089135425273470480054912544 : Int) * 1189943860268094765170045232331498974307184034680700890750936160968864046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH3)) = q11EdgeS002G000082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 2 3 q11EdgeS002G000082P06LogH3 q11EdgeS002G000082P06LogH2 q11EdgeS002G000082P06LogH3_exact hBridge32
theorem q11EdgeS002G000082P06LogH1_exact : hsum (q11EdgeS002G000082P06LogY ^ 2) 1 5 = q11EdgeS002G000082P06LogH1 := by
  have hBridge1 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt2 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge6 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge8 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogH1 = N3.frac (5670030405004517591482443686704763905526565464446602896919381155471029216698182133433740326395137323) (17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P06LogH2 = N3.frac (237998113793899617498764014564086210784971110142089135425273470480054912544) (1189943860268094765170045232331498974307184034680700890750936160968864046875) := rfl
  have hInt19 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1189943860268094765170045232331498974307184034680700890750936160968864046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5669843457290180841677239193811849337197212093277693153411808760902625763156017488051326944816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261833607777583516689 : Int) * (237998113793899617498764014564086210784971110142089135425273470480054912544 : Int) * (5669843457290180841677239193811849337197212093277693153411808760902625763156017488051326944816796875 : Int) = (62315904778916601734830964304856109784457056303247835857464856134484514054881794137793859446816 : Int) * 4764799119189339857374225 * 1189943860268094765170045232331498974307184034680700890750936160968864046875 := rfl
  have hBridge23 : ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH2) = N3.frac (62315904778916601734830964304856109784457056303247835857464856134484514054881794137793859446816) (5669843457290180841677239193811849337197212093277693153411808760902625763156017488051326944816796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5669843457290180841677239193811849337197212093277693153411808760902625763156017488051326944816796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5669843457290180841677239193811849337197212093277693153411808760902625763156017488051326944816796875 + (62315904778916601734830964304856109784457056303247835857464856134484514054881794137793859446816 : Int) * 3) * (17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625 : Int) = (5670030405004517591482443686704763905526565464446602896919381155471029216698182133433740326395137323 : Int) * 3 * 5669843457290180841677239193811849337197212093277693153411808760902625763156017488051326944816796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH2)) = N3.frac (5670030405004517591482443686704763905526565464446602896919381155471029216698182133433740326395137323) (17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5670030405004517591482443686704763905526565464446602896919381155471029216698182133433740326395137323 : Int) * 17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625 = (5670030405004517591482443686704763905526565464446602896919381155471029216698182133433740326395137323 : Int) * 17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH2)) = q11EdgeS002G000082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 1 4 q11EdgeS002G000082P06LogH2 q11EdgeS002G000082P06LogH1 q11EdgeS002G000082P06LogH2_exact hBridge32
theorem q11EdgeS002G000082P06LogH0_exact : hsum (q11EdgeS002G000082P06LogY ^ 2) 0 6 = q11EdgeS002G000082P06LogH0 := by
  have hBridge1 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt2 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge6 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge8 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P06LogH0 = N3.frac (27016159979410078795270003331712489731263198695134277898225265145654358825884413682687789782548096874112655688978215157974724) (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P06LogH1 = N3.frac (5670030405004517591482443686704763905526565464446602896919381155471029216698182133433740326395137323) (17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625) := rfl
  have hInt19 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (261833607777583516689 : Int) * (5670030405004517591482443686704763905526565464446602896919381155471029216698182133433740326395137323 : Int) * (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 : Int) = (494868172383641958109922813793723037392908113875501743851138945330291575734409602972783009863410852835526543602472427849 : Int) * 4764799119189339857374225 * 17009530371870542525031717581435548011591636279833079460235426282707877289468052464153980834450390625 := rfl
  have hBridge23 : ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH1) = N3.frac (494868172383641958109922813793723037392908113875501743851138945330291575734409602972783009863410852835526543602472427849) (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 + (494868172383641958109922813793723037392908113875501743851138945330291575734409602972783009863410852835526543602472427849 : Int) * 1) * (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 : Int) = (27016159979410078795270003331712489731263198695134277898225265145654358825884413682687789782548096874112655688978215157974724 : Int) * 1 * 27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH1)) = N3.frac (27016159979410078795270003331712489731263198695134277898225265145654358825884413682687789782548096874112655688978215157974724) (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27016159979410078795270003331712489731263198695134277898225265145654358825884413682687789782548096874112655688978215157974724 : Int) * 27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 = (27016159979410078795270003331712489731263198695134277898225265145654358825884413682687789782548096874112655688978215157974724 : Int) * 27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P06LogY ^ 2) * q11EdgeS002G000082P06LogH1)) = q11EdgeS002G000082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 0 5 q11EdgeS002G000082P06LogH1 q11EdgeS002G000082P06LogH0 q11EdgeS002G000082P06LogH1_exact hBridge32
theorem q11EdgeS002G000082P06LogP0_exact : (q11EdgeS002G000082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P06LogP0 := by
  have hBridge1 : q11EdgeS002G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P06LogP1_exact : (q11EdgeS002G000082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P06LogP1 := by
  have hBridge1 : q11EdgeS002G000082P06LogP1 = N3.frac (261833607777583516689) (4764799119189339857374225) := rfl
  have hBridge2 : q11EdgeS002G000082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt4 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge8 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge10 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (261833607777583516689 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 1 * 4764799119189339857374225 := rfl
  have hBridge15 : (q11EdgeS002G000082P06LogP0 * (q11EdgeS002G000082P06LogY ^ 2)) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261833607777583516689 : Int) * 4764799119189339857374225 = (261833607777583516689 : Int) * 4764799119189339857374225 := rfl
  have hBridge19 : (q11EdgeS002G000082P06LogP0 * (q11EdgeS002G000082P06LogY ^ 2)) = q11EdgeS002G000082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 0 q11EdgeS002G000082P06LogP0 q11EdgeS002G000082P06LogP1 q11EdgeS002G000082P06LogP0_exact hBridge19
theorem q11EdgeS002G000082P06LogP2_exact : (q11EdgeS002G000082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P06LogP2 := by
  have hBridge1 : q11EdgeS002G000082P06LogP2 = N3.frac (68556838161825443441487259872432341522721) (22703310646227508932252435448206041865111694350625) := rfl
  have hBridge2 : q11EdgeS002G000082P06LogP1 = N3.frac (261833607777583516689) (4764799119189339857374225) := rfl
  have hBridge3 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt4 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge8 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge10 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge9.trans hBridge8
  have hInt11 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22703310646227508932252435448206041865111694350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (261833607777583516689 : Int) * (261833607777583516689 : Int) * (22703310646227508932252435448206041865111694350625 : Int) = (68556838161825443441487259872432341522721 : Int) * 4764799119189339857374225 * 4764799119189339857374225 := rfl
  have hBridge15 : (q11EdgeS002G000082P06LogP1 * (q11EdgeS002G000082P06LogY ^ 2)) = N3.frac (68556838161825443441487259872432341522721) (22703310646227508932252435448206041865111694350625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22703310646227508932252435448206041865111694350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22703310646227508932252435448206041865111694350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68556838161825443441487259872432341522721 : Int) * 22703310646227508932252435448206041865111694350625 = (68556838161825443441487259872432341522721 : Int) * 22703310646227508932252435448206041865111694350625 := rfl
  have hBridge19 : (q11EdgeS002G000082P06LogP1 * (q11EdgeS002G000082P06LogY ^ 2)) = q11EdgeS002G000082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 1 q11EdgeS002G000082P06LogP1 q11EdgeS002G000082P06LogP2 q11EdgeS002G000082P06LogP1_exact hBridge19
theorem q11EdgeS002G000082P06LogP3_exact : (q11EdgeS002G000082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P06LogP3 := by
  have hBridge1 : q11EdgeS002G000082P06LogP3 = N3.frac (17950484273734672871609969479933854176346285530103072376190769) (108176714569826796833640475666499906755198548607336444613721469178987640625) := rfl
  have hBridge2 : q11EdgeS002G000082P06LogP2 = N3.frac (68556838161825443441487259872432341522721) (22703310646227508932252435448206041865111694350625) := rfl
  have hBridge3 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt4 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge8 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge10 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge9.trans hBridge8
  have hInt11 : (22703310646227508932252435448206041865111694350625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108176714569826796833640475666499906755198548607336444613721469178987640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68556838161825443441487259872432341522721 : Int) * (261833607777583516689 : Int) * (108176714569826796833640475666499906755198548607336444613721469178987640625 : Int) = (17950484273734672871609969479933854176346285530103072376190769 : Int) * 22703310646227508932252435448206041865111694350625 * 4764799119189339857374225 := rfl
  have hBridge15 : (q11EdgeS002G000082P06LogP2 * (q11EdgeS002G000082P06LogY ^ 2)) = N3.frac (17950484273734672871609969479933854176346285530103072376190769) (108176714569826796833640475666499906755198548607336444613721469178987640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108176714569826796833640475666499906755198548607336444613721469178987640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108176714569826796833640475666499906755198548607336444613721469178987640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17950484273734672871609969479933854176346285530103072376190769 : Int) * 108176714569826796833640475666499906755198548607336444613721469178987640625 = (17950484273734672871609969479933854176346285530103072376190769 : Int) * 108176714569826796833640475666499906755198548607336444613721469178987640625 := rfl
  have hBridge19 : (q11EdgeS002G000082P06LogP2 * (q11EdgeS002G000082P06LogY ^ 2)) = q11EdgeS002G000082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 2 q11EdgeS002G000082P06LogP2 q11EdgeS002G000082P06LogP3 q11EdgeS002G000082P06LogP2_exact hBridge19
theorem q11EdgeS002G000082P06LogP4_exact : (q11EdgeS002G000082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P06LogP4 := by
  have hBridge1 : q11EdgeS002G000082P06LogP4 = N3.frac (4700040058746725446779883253310481417803688770947848785580151558295692712959243841) (515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625) := rfl
  have hBridge2 : q11EdgeS002G000082P06LogP3 = N3.frac (17950484273734672871609969479933854176346285530103072376190769) (108176714569826796833640475666499906755198548607336444613721469178987640625) := rfl
  have hBridge3 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt4 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge8 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge10 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge9.trans hBridge8
  have hInt11 : (108176714569826796833640475666499906755198548607336444613721469178987640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17950484273734672871609969479933854176346285530103072376190769 : Int) * (261833607777583516689 : Int) * (515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625 : Int) = (4700040058746725446779883253310481417803688770947848785580151558295692712959243841 : Int) * 108176714569826796833640475666499906755198548607336444613721469178987640625 * 4764799119189339857374225 := rfl
  have hBridge15 : (q11EdgeS002G000082P06LogP3 * (q11EdgeS002G000082P06LogY ^ 2)) = N3.frac (4700040058746725446779883253310481417803688770947848785580151558295692712959243841) (515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4700040058746725446779883253310481417803688770947848785580151558295692712959243841 : Int) * 515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625 = (4700040058746725446779883253310481417803688770947848785580151558295692712959243841 : Int) * 515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625 := rfl
  have hBridge19 : (q11EdgeS002G000082P06LogP3 * (q11EdgeS002G000082P06LogY ^ 2)) = q11EdgeS002G000082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 3 q11EdgeS002G000082P06LogP3 q11EdgeS002G000082P06LogP4 q11EdgeS002G000082P06LogP3_exact hBridge19
theorem q11EdgeS002G000082P06LogP5_exact : (q11EdgeS002G000082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P06LogP5 := by
  have hBridge1 : q11EdgeS002G000082P06LogP5 = N3.frac (1230628445280820700628516294123444371540036190842051065569109144626044157374902589945724356815043962449) (2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625) := rfl
  have hBridge2 : q11EdgeS002G000082P06LogP4 = N3.frac (4700040058746725446779883253310481417803688770947848785580151558295692712959243841) (515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625) := rfl
  have hBridge3 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt4 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge8 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge10 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge9.trans hBridge8
  have hInt11 : (515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4700040058746725446779883253310481417803688770947848785580151558295692712959243841 : Int) * (261833607777583516689 : Int) * (2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625 : Int) = (1230628445280820700628516294123444371540036190842051065569109144626044157374902589945724356815043962449 : Int) * 515440314299107349243385381255622667017928372116153923037437160082056887559637953459211540437890625 * 4764799119189339857374225 := rfl
  have hBridge15 : (q11EdgeS002G000082P06LogP4 * (q11EdgeS002G000082P06LogY ^ 2)) = N3.frac (1230628445280820700628516294123444371540036190842051065569109144626044157374902589945724356815043962449) (2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1230628445280820700628516294123444371540036190842051065569109144626044157374902589945724356815043962449 : Int) * 2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625 = (1230628445280820700628516294123444371540036190842051065569109144626044157374902589945724356815043962449 : Int) * 2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625 := rfl
  have hBridge19 : (q11EdgeS002G000082P06LogP4 * (q11EdgeS002G000082P06LogY ^ 2)) = q11EdgeS002G000082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 4 q11EdgeS002G000082P06LogP4 q11EdgeS002G000082P06LogP5 q11EdgeS002G000082P06LogP4_exact hBridge19
theorem q11EdgeS002G000082P06LogP6_exact : (q11EdgeS002G000082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P06LogP6 := by
  have hBridge1 : q11EdgeS002G000082P06LogP6 = N3.frac (322219885661595806184808754907404915645021559862279445809447358821069421709934518109309453051448471563278751404230680811361) (11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625) := rfl
  have hBridge2 : q11EdgeS002G000082P06LogP5 = N3.frac (1230628445280820700628516294123444371540036190842051065569109144626044157374902589945724356815043962449) (2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625) := rfl
  have hBridge3 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hInt4 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge8 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge10 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge9.trans hBridge8
  have hInt11 : (2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1230628445280820700628516294123444371540036190842051065569109144626044157374902589945724356815043962449 : Int) * (261833607777583516689 : Int) * (11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625 : Int) = (322219885661595806184808754907404915645021559862279445809447358821069421709934518109309453051448471563278751404230680811361 : Int) * 2455969555567063195755626673536245091656891435183672945134674000609911684937152661189528818139839405750892742039510244140625 * 4764799119189339857374225 := rfl
  have hBridge15 : (q11EdgeS002G000082P06LogP5 * (q11EdgeS002G000082P06LogY ^ 2)) = N3.frac (322219885661595806184808754907404915645021559862279445809447358821069421709934518109309453051448471563278751404230680811361) (11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (322219885661595806184808754907404915645021559862279445809447358821069421709934518109309453051448471563278751404230680811361 : Int) * 11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625 = (322219885661595806184808754907404915645021559862279445809447358821069421709934518109309453051448471563278751404230680811361 : Int) * 11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625 := rfl
  have hBridge19 : (q11EdgeS002G000082P06LogP5 * (q11EdgeS002G000082P06LogY ^ 2)) = q11EdgeS002G000082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06LogY ^ 2) 5 q11EdgeS002G000082P06LogP5 q11EdgeS002G000082P06LogP6 q11EdgeS002G000082P06LogP5_exact hBridge19
def q11EdgeS002G000082P06LogPositive : QI := ⟨((745821862031 : Rat) / 1099511627776), ((745821862033 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P06LogPositive_exact : logPos q11EdgeS002G000082P06LogArgument q11EdgeS002G000082P06LogK = q11EdgeS002G000082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P06LogArgument q11EdgeS002G000082P06LogK q11EdgeS002G000082P06LogDown q11EdgeS002G000082P06LogUp q11EdgeS002G000082P06LogY q11EdgeS002G000082P06LogH0 q11EdgeS002G000082P06LogP6 q11EdgeS002G000082P06LogPositive
    q11EdgeS002G000082P06LogDown_exact q11EdgeS002G000082P06LogUp_exact q11EdgeS002G000082P06LogY_exact q11EdgeS002G000082P06LogH0_exact q11EdgeS002G000082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P06LogDown = N3.frac (1083330354409) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P06LogUp = N3.frac (541665177205) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082P06LogY = N3.frac (-16181273367) (2182841982185) := rfl
  have hBridge7 : q11EdgeS002G000082P06LogH0 = N3.frac (27016159979410078795270003331712489731263198695134277898225265145654358825884413682687789782548096874112655688978215157974724) (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875) := rfl
  have hBridge8 : q11EdgeS002G000082P06LogP6 = N3.frac (322219885661595806184808754907404915645021559862279445809447358821069421709934518109309453051448471563278751404230680811361) (11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1083330354409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083330354408 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2182841982185 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2182841982184 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-16181273367 : Int) * 1 < (0 : Int) * 2182841982185 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16181273366 rfl
  have hBridge16 : q11EdgeS002G000082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082P06LogY) = N3.frac (16181273367) (2182841982185) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16181273367) (2182841982185))
  have hInt18 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-16181273367 : Int) * (27016159979410078795270003331712489731263198695134277898225265145654358825884413682687789782548096874112655688978215157974724 : Int) * (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 : Int) = (-437155869953439576381273950485440576589750184312805443443329219467890252256744853344086321784440241345615067257704228378932099120375708 : Int) * 2182841982185 * 27015665111237695153311893408898696008225805787020402396481414006709028534308679273084816999538233463259820162434612685546875 := rfl
  have hBridge22 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0) = N3.frac (-437155869953439576381273950485440576589750184312805443443329219467890252256744853344086321784440241345615067257704228378932099120375708) (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-437155869953439576381273950485440576589750184312805443443329219467890252256744853344086321784440241345615067257704228378932099120375708 : Int) * (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 : Int) = (-874311739906879152762547900970881153179500368625610886886658438935780504513489706688172643568880482691230134515408456757864198240751416 : Int) * 1 * 58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) = N3.frac (-874311739906879152762547900970881153179500368625610886886658438935780504513489706688172643568880482691230134515408456757864198240751416) (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25544056882167249295274050180721755501807106159952691407060898006892755308037229244925442424097749275579673861168345745845812208292830307155266583001217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16181273367 : Int) * (322219885661595806184808754907404915645021559862279445809447358821069421709934518109309453051448471563278751404230680811361 : Int) * (25544056882167249295274050180721755501807106159952691407060898006892755308037229244925442424097749275579673861168345745845812208292830307155266583001217041015625 : Int) = (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487 : Int) * 2182841982185 * 11702201575121777185920241019684818813039218282517179488989331615956490687966472539491246143850218810280964891789573085489951506474731746504150390625 := rfl
  have hBridge32 : ((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) = N3.frac (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487) (25544056882167249295274050180721755501807106159952691407060898006892755308037229244925442424097749275579673861168345745845812208292830307155266583001217041015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2182841982185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-16181273367 : Int) * (-16181273367 : Int) * (4764799119189339857374225 : Int) = (261833607777583516689 : Int) * 2182841982185 * 2182841982185 := rfl
  have hBridge37 : (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) = N3.frac (261833607777583516689) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082P06LogY ^ 2) = (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogY) := pow_two q11EdgeS002G000082P06LogY
  have hBridge39 : (q11EdgeS002G000082P06LogY ^ 2) = N3.frac (261833607777583516689) (4764799119189339857374225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4764799119189339857374225 - (261833607777583516689 : Int) * 1) * (4764799119189339857374225 : Int) = (4764537285581562273857536 : Int) * 1 * 4764799119189339857374225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2)) = N3.frac (4764537285581562273857536) (4764799119189339857374225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25544056882167249295274050180721755501807106159952691407060898006892755308037229244925442424097749275579673861168345745845812208292830307155266583001217041015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4764799119189339857374225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25542653193910214951176908292793663812742727725542732990776680967483142826590345966524224517198463799728892251910455157372620530838620447877650553241600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4764537285581562273857536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487 : Int) * 4764799119189339857374225 * (25542653193910214951176908292793663812742727725542732990776680967483142826590345966524224517198463799728892251910455157372620530838620447877650553241600000000000 : Int) = (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487 : Int) * 25544056882167249295274050180721755501807106159952691407060898006892755308037229244925442424097749275579673861168345745845812208292830307155266583001217041015625 * (4764537285581562273857536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))) = N3.frac (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487) (25542653193910214951176908292793663812742727725542732990776680967483142826590345966524224517198463799728892251910455157372620530838620447877650553241600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25542653193910214951176908292793663812742727725542732990776680967483142826590345966524224517198463799728892251910455157372620530838620447877650553241600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487 : Int) * (12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000 : Int) = (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487 : Int) * 1 * 25542653193910214951176908292793663812742727725542732990776680967483142826590345966524224517198463799728892251910455157372620530838620447877650553241600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2)))) = N3.frac (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487) (12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G000082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G000082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G000082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((541665177205 : Int) * 1099511627776 - (1083330354409 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G000082P06LogUp - q11EdgeS002G000082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083330354409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1083330354409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1083330354409 : Int) = (1 : Int) * 1099511627776 * (1083330354409 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082P06LogUp - q11EdgeS002G000082P06LogDown) / q11EdgeS002G000082P06LogDown) = N3.frac (1) (1083330354409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28096918513301236446294599122073030194017000498097006289854349064231457109249380563176646968918310179701781477101500673109882583922482492665415608565760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-874311739906879152762547900970881153179500368625610886886658438935780504513489706688172643568880482691230134515408456757864198240751416 : Int) * 12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000 - (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487 : Int) * 58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875) * (28096918513301236446294599122073030194017000498097006289854349064231457109249380563176646968918310179701781477101500673109882583922482492665415608565760000000000 : Int) = (-416569088400801487484695358109035525315375328446793951540426356032722260723656309183916442666009276282325927838422289032741835070628748455149025163689098136569 : Int) * 58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 * 12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) = N3.frac (-416569088400801487484695358109035525315375328446793951540426356032722260723656309183916442666009276282325927838422289032741835070628748455149025163689098136569) (28096918513301236446294599122073030194017000498097006289854349064231457109249380563176646968918310179701781477101500673109882583922482492665415608565760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28096918513301236446294599122073030194017000498097006289854349064231457109249380563176646968918310179701781477101500673109882583922482492665415608565760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-416569088400801487484695358109035525315375328446793951540426356032722260723656309183916442666009276282325927838422289032741835070628748455149025163689098136569 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28096918513301236446294599122073030194017000498097006289854349064231457109249380563176646968918310179701781477101500673109882583922482492665415608565760000000000) * (1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 : Int) = (930602087964671912908804880109153706849000043228875693885720196056095692210825752112900245007753827079238062468779901283359091934858413331556075016599261055346037050379 : Int) * 28096918513301236446294599122073030194017000498097006289854349064231457109249380563176646968918310179701781477101500673109882583922482492665415608565760000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) + ((q11EdgeS002G000082P06LogK : Rat) * L2.lo)) = N3.frac (930602087964671912908804880109153706849000043228875693885720196056095692210825752112900245007753827079238062468779901283359091934858413331556075016599261055346037050379) (1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-874311739906879152762547900970881153179500368625610886886658438935780504513489706688172643568880482691230134515408456757864198240751416 : Int) * 12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000 + (5213928054173765393337139785771621712611668992740298584387930304279863151973055017196148247422740033679739315294291766537153700322487 : Int) * 58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875) * (140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000 : Int) = (-2082845442004007437423476675838760434754037988816894470726454102706893463331712689385115519173057038004419260876850001863428434398878805801326262001064083588131 : Int) * 58970927981460239007146100876215866312457364969208459112171814019916358734366082743109886858900021762635363215035398629971886725732421875 * 12771326596955107475588454146396831906371363862771366495388340483741571413295172983262112258599231899864446125955227578686310265419310223938825276620800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) = N3.frac (-2082845442004007437423476675838760434754037988816894470726454102706893463331712689385115519173057038004419260876850001863428434398878805801326262001064083588131) (140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083330354409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2082845442004007437423476675838760434754037988816894470726454102706893463331712689385115519173057038004419260876850001863428434398878805801326262001064083588131 : Int) * 1083330354409 + (1 : Int) * 140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000) * (140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000 : Int) = (-2082845441874328995390763449158421995812718774712158470758665876713507921316462742034328305516334128107082551754695936055219306668675946851470377917864083588131 : Int) * 140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000 * 1083330354409 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) + ((q11EdgeS002G000082P06LogUp - q11EdgeS002G000082P06LogDown) / q11EdgeS002G000082P06LogDown)) = N3.frac (-2082845441874328995390763449158421995812718774712158470758665876713507921316462742034328305516334128107082551754695936055219306668675946851470377917864083588131) (140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2082845441874328995390763449158421995812718774712158470758665876713507921316462742034328305516334128107082551754695936055219306668675946851470377917864083588131 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000) * (1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 : Int) = (930602087965938303945652516182916029241535500876650854412219716621921750938863745757494104317909678213226639834815126478739939357416765858800451587108966324467531953141 : Int) * 140484592566506182231472995610365150970085002490485031449271745321157285546246902815883234844591550898508907385507503365549412919612412463327078042828800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) + ((q11EdgeS002G000082P06LogUp - q11EdgeS002G000082P06LogDown) / q11EdgeS002G000082P06LogDown)) + ((q11EdgeS002G000082P06LogK : Rat) * L2.hi)) = N3.frac (930602087965938303945652516182916029241535500876650854412219716621921750938863745757494104317909678213226639834815126478739939357416765858800451587108966324467531953141) (1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (745821862031 : Int) * 1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 ≤ (930602087964671912908804880109153706849000043228875693885720196056095692210825752112900245007753827079238062468779901283359091934858413331556075016599261055346037050379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 776632299321625634712860326683606042295612792002753928899821298350530099278527395798969942683306442433565331206887209227970071914393454254741006970284824213020007727104 rfl
  have hInt115 : (930602087964671912908804880109153706849000043228875693885720196056095692210825752112900245007753827079238062468779901283359091934858413331556075016599261055346037050379 : Int) * 1099511627776 < ((745821862031 : Int)+1) * 1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595287549960661301141368146073866135146623560443388956346973089551396517384040014512389772595907921809685717479709503326223413628696511207437489541715175786979992272895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) + ((q11EdgeS002G000082P06LogK : Rat) * L2.lo))) = N3.frac (745821862031) 1099511627776 := root129_rdn_cert (745821862031 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((745821862033 : Int)-1) * 1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 < (930602087965938303945652516182916029241535500876650854412219716621921750938863745757494104317909678213226639834815126478739939357416765858800451587108966324467531953141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 797124120364619434018700552280889734955751254907800084268025300592229965556497058011002555986608257310215312448213682505204875946611359576004988916063834259353466044415 rfl
  have hInt119 : (930602087965938303945652516182916029241535500876650854412219716621921750938863745757494104317909678213226639834815126478739939357416765858800451587108966324467531953141 : Int) * 1099511627776 ≤ (745821862033 : Int) * 1371919849282286935854228472757472177442236352446142885246794387901926616662567410311359715279214364243251048686596712554193485543089965462178496512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574795728917667501835527920476582442486485097538342800978769087309696651106070352300357159292606106933035736238383030048988609596478605886173507595936165740646533955584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) + ((q11EdgeS002G000082P06LogUp - q11EdgeS002G000082P06LogDown) / q11EdgeS002G000082P06LogDown)) + ((q11EdgeS002G000082P06LogK : Rat) * L2.hi))) = N3.frac (745821862033) 1099511627776 := root129_rup_cert (745821862033 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082P06LogPositive.lo = N3.frac (745821862031) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G000082P06LogPositive.hi = N3.frac (745821862033) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (745821862031 : Int) * 1099511627776 = (745821862031 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) + ((q11EdgeS002G000082P06LogK : Rat) * L2.lo))) = q11EdgeS002G000082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (745821862033 : Int) * 1099511627776 = (745821862033 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082P06LogY * q11EdgeS002G000082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P06LogY) * q11EdgeS002G000082P06LogP6) / ((1 : Rat) - (q11EdgeS002G000082P06LogY ^ 2))))) + ((q11EdgeS002G000082P06LogUp - q11EdgeS002G000082P06LogDown) / q11EdgeS002G000082P06LogDown)) + ((q11EdgeS002G000082P06LogK : Rat) * L2.hi))) = q11EdgeS002G000082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082P06LogValue : QI := ⟨((745821862031 : Rat) / 1099511627776), ((745821862033 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P06LogValue_exact : logI q11EdgeS002G000082P06LogArgument = q11EdgeS002G000082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P06LogArgument q11EdgeS002G000082P06LogK q11EdgeS002G000082P06LogPositive q11EdgeS002G000082P06LogValue q11EdgeS002G000082P06LogK_exact q11EdgeS002G000082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P06LogArgument = N3.frac (12119492984022188459603408258488496495761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (12119492984022188459603408258488496495761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12119492984022188459603408258488496495760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P06LogPositive.lo = N3.frac (745821862031) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082P06LogPositive.hi = N3.frac (745821862033) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082P06LogValue.lo = N3.frac (745821862031) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082P06LogValue.hi = N3.frac (745821862033) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (745821862031 : Int) * 1099511627776 = (745821862031 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082P06LogPositive.lo = q11EdgeS002G000082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (745821862033 : Int) * 1099511627776 = (745821862033 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082P06LogPositive.hi = q11EdgeS002G000082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P06AtanMagnitude : Rat := ((109531568824435536681 : Rat) / 11060217668750000000)
def q11EdgeS002G000082P06AtanReduced : Rat := ((11060217668750000000 : Rat) / 109531568824435536681)
def q11EdgeS002G000082P06AtanRatio : Rat := ((11060217668750000000 : Rat) / 109531568824435536681)
def q11EdgeS002G000082P06AtanDown : Rat := ((111025871929 : Rat) / 1099511627776)
def q11EdgeS002G000082P06AtanUp : Rat := ((55512935965 : Rat) / 549755813888)
def q11EdgeS002G000082P06AtanIndex : Nat := 0
theorem q11EdgeS002G000082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P06AtanArgument = q11EdgeS002G000082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P06AtanArgument = N3.frac (109531568824435536681) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (109531568824435536681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109531568824435536681 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P06AtanMagnitude = N3.frac (109531568824435536681) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109531568824435536681 : Int) * 11060217668750000000 = (109531568824435536681 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082P06AtanArgument = q11EdgeS002G000082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P06AtanMagnitude = q11EdgeS002G000082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P06AtanMagnitude = N3.frac (109531568824435536681) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (109531568824435536681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98471351155685536680 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (109531568824435536681 : Int) = (11060217668750000000 : Int) * 1 * (109531568824435536681 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P06AtanMagnitude) = N3.frac (11060217668750000000) (109531568824435536681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P06AtanReduced = N3.frac (11060217668750000000) (109531568824435536681) := rfl
  have hInt14 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 109531568824435536681 = (11060217668750000000 : Int) * 109531568824435536681 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P06AtanMagnitude) = q11EdgeS002G000082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P06AtanIndex_exact : atIdx q11EdgeS002G000082P06AtanReduced = q11EdgeS002G000082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P06AtanReduced = N3.frac (11060217668750000000) (109531568824435536681) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (109531568824435536681 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109531568824435536680 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 109531568824435536681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21049827474435536680 rfl
  have hBridge13 : q11EdgeS002G000082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P06AtanIndex]
theorem q11EdgeS002G000082P06AtanRatio_exact : (q11EdgeS002G000082P06AtanReduced - (q11EdgeS002G000082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P06AtanReduced * ((q11EdgeS002G000082P06AtanIndex : Rat) / 4)) = q11EdgeS002G000082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P06AtanReduced = N3.frac (11060217668750000000) (109531568824435536681) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 109531568824435536681) * (109531568824435536681 : Int) = (11060217668750000000 : Int) * 109531568824435536681 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P06AtanReduced - ((q11EdgeS002G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (109531568824435536681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 109531568824435536681 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P06AtanReduced * ((q11EdgeS002G000082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P06AtanReduced * ((q11EdgeS002G000082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (109531568824435536681 : Int) = (11060217668750000000 : Int) * 109531568824435536681 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P06AtanReduced - ((q11EdgeS002G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P06AtanReduced * ((q11EdgeS002G000082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (109531568824435536681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P06AtanRatio = N3.frac (11060217668750000000) (109531568824435536681) := rfl
  have hInt35 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (109531568824435536681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 109531568824435536681 = (11060217668750000000 : Int) * 109531568824435536681 := rfl
  have hBridge38 : ((q11EdgeS002G000082P06AtanReduced - ((q11EdgeS002G000082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P06AtanReduced * ((q11EdgeS002G000082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P06AtanDown_exact : rdn q11EdgeS002G000082P06AtanRatio = q11EdgeS002G000082P06AtanDown := by
  have hBridge1 : q11EdgeS002G000082P06AtanRatio = N3.frac (11060217668750000000) (109531568824435536681) := rfl
  have hInt2 : 0 < (109531568824435536681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (111025871929 : Int) * 109531568824435536681 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39959485938912272351 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((111025871929 : Int)+1) * 109531568824435536681 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69572082885523264329 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P06AtanRatio) = N3.frac (111025871929) 1099511627776 := root129_rdn_cert (111025871929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111025871929 : Int) * 1099511627776 = (111025871929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P06AtanRatio) = q11EdgeS002G000082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P06AtanUp_exact : rup q11EdgeS002G000082P06AtanRatio = q11EdgeS002G000082P06AtanUp := by
  have hBridge1 : q11EdgeS002G000082P06AtanRatio = N3.frac (11060217668750000000) (109531568824435536681) := rfl
  have hInt2 : 0 < (109531568824435536681 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((111025871930 : Int)-1) * 109531568824435536681 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39959485938912272350 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (111025871930 : Int) * 109531568824435536681 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69572082885523264330 rfl
  have hBridge5 : (rup q11EdgeS002G000082P06AtanRatio) = N3.frac (111025871930) 1099511627776 := root129_rup_cert (111025871930 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P06AtanUp = N3.frac (55512935965) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (111025871930 : Int) * 549755813888 = (55512935965 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P06AtanRatio) = q11EdgeS002G000082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P06AtanH0 : Rat := ((1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G000082P06AtanH1 : Rat := ((350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G000082P06AtanH2 : Rat := ((173653921093456356203669250851865842237480798512175767586823752631676880899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G000082P06AtanH3 : Rat := ((143550771666732545486948651201487337337819617596895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G000082P06AtanH4 : Rat := ((13187243317622568530138567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G000082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P06AtanP1 : Rat := ((12326744237594710181041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G000082P06AtanP2 : Rat := ((151948623499074392763018427020867818995843681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G000082P06AtanP3 : Rat := ((1873031819127663439215877181020309295488974568639565411354045851921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G000082P06AtanP4 : Rat := ((23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G000082P06AtanP5 : Rat := ((284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G000082P06AtanP6 : Rat := ((3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G000082P06AtanH6_exact : hsum (-q11EdgeS002G000082P06AtanDown ^ 2) 6 0 = q11EdgeS002G000082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge8 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (-12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P06AtanH5_exact : hsum (-q11EdgeS002G000082P06AtanDown ^ 2) 5 1 = q11EdgeS002G000082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge8 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (-12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12326744237594710181041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH6)) = q11EdgeS002G000082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P06AtanDown ^ 2) 5 0 q11EdgeS002G000082P06AtanH6 q11EdgeS002G000082P06AtanH5 q11EdgeS002G000082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef2f890078a6c16b : q11EdgeS002G000082P06AtanH4 = N3.frac (13187243317622568530138567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanH4_exact : hsum (-q11EdgeS002G000082P06AtanDown ^ 2) 4 2 = q11EdgeS002G000082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge8 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (-12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P06AtanH4 = N3.frac (13187243317622568530138567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef2f890078a6c16b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12326744237594710181041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12326744237594710181041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH5) = N3.frac (-12326744237594710181041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12326744237594710181041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13187243317622568530138567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH5)) = N3.frac (13187243317622568530138567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13187243317622568530138567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13187243317622568530138567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH5)) = q11EdgeS002G000082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P06AtanDown ^ 2) 4 1 q11EdgeS002G000082P06AtanH5 q11EdgeS002G000082P06AtanH4 q11EdgeS002G000082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_67b9117642d757df : q11EdgeS002G000082P06AtanH3 = N3.frac (143550771666732545486948651201487337337819617596895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanH3_exact : hsum (-q11EdgeS002G000082P06AtanDown ^ 2) 3 3 = q11EdgeS002G000082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge8 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (-12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P06AtanH3 = N3.frac (143550771666732545486948651201487337337819617596895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67b9117642d757df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P06AtanH4 = N3.frac (13187243317622568530138567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef2f890078a6c16b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12326744237594710181041 : Int) * (13187243317622568530138567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-162555775575263345030878176774954515445386308247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH4) = N3.frac (-162555775575263345030878176774954515445386308247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-162555775575263345030878176774954515445386308247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143550771666732545486948651201487337337819617596895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH4)) = N3.frac (143550771666732545486948651201487337337819617596895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143550771666732545486948651201487337337819617596895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143550771666732545486948651201487337337819617596895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH4)) = q11EdgeS002G000082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P06AtanDown ^ 2) 3 2 q11EdgeS002G000082P06AtanH4 q11EdgeS002G000082P06AtanH3 q11EdgeS002G000082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b328314fcf0ea51a : q11EdgeS002G000082P06AtanH2 = N3.frac (173653921093456356203669250851865842237480798512175767586823752631676880899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanH2_exact : hsum (-q11EdgeS002G000082P06AtanDown ^ 2) 2 4 = q11EdgeS002G000082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge8 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (-12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P06AtanH2 = N3.frac (173653921093456356203669250851865842237480798512175767586823752631676880899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b328314fcf0ea51a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P06AtanH3 = N3.frac (143550771666732545486948651201487337337819617596895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_67b9117642d757df
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12326744237594710181041 : Int) * (143550771666732545486948651201487337337819617596895 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-252787663920738485015440344336618165888021455702101853443052259258495385 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH3) = N3.frac (-252787663920738485015440344336618165888021455702101853443052259258495385) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-252787663920738485015440344336618165888021455702101853443052259258495385 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173653921093456356203669250851865842237480798512175767586823752631676880899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH3)) = N3.frac (173653921093456356203669250851865842237480798512175767586823752631676880899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173653921093456356203669250851865842237480798512175767586823752631676880899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173653921093456356203669250851865842237480798512175767586823752631676880899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH3)) = q11EdgeS002G000082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P06AtanDown ^ 2) 2 3 q11EdgeS002G000082P06AtanH3 q11EdgeS002G000082P06AtanH2 q11EdgeS002G000082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_39c1580d3181287b : q11EdgeS002G000082P06AtanH1 = N3.frac (350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanH1_exact : hsum (-q11EdgeS002G000082P06AtanDown ^ 2) 1 5 = q11EdgeS002G000082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge8 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (-12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P06AtanH1 = N3.frac (350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39c1580d3181287b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P06AtanH2 = N3.frac (173653921093456356203669250851865842237480798512175767586823752631676880899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b328314fcf0ea51a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12326744237594710181041 : Int) * (173653921093456356203669250851865842237480798512175767586823752631676880899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2140587471174489632096568094470660935140615596967816967630868384071609668881627187093858484835859 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH2) = N3.frac (-2140587471174489632096568094470660935140615596967816967630868384071609668881627187093858484835859) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2140587471174489632096568094470660935140615596967816967630868384071609668881627187093858484835859 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH2)) = N3.frac (350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH2)) = q11EdgeS002G000082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P06AtanDown ^ 2) 1 4 q11EdgeS002G000082P06AtanH2 q11EdgeS002G000082P06AtanH1 q11EdgeS002G000082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82fe3e3505fd1667 : q11EdgeS002G000082P06AtanH0 = N3.frac (1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanH0_exact : hsum (-q11EdgeS002G000082P06AtanDown ^ 2) 0 6 = q11EdgeS002G000082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge8 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (-12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P06AtanH0 = N3.frac (1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82fe3e3505fd1667
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P06AtanH1 = N3.frac (350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_39c1580d3181287b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-12326744237594710181041 : Int) * (350297273455775673963082013423505437974305630591879890073630996906594645084924063566694885859699181 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4318024897016121218304265194496220592041356597197653631836886954193146637586198288498634180071906177693000427858309427421 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH1) = N3.frac (-4318024897016121218304265194496220592041356597197653631836886954193146637586198288498634180071906177693000427858309427421) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4318024897016121218304265194496220592041356597197653631836886954193146637586198288498634180071906177693000427858309427421 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH1)) = N3.frac (1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P06AtanDown ^ 2)) * q11EdgeS002G000082P06AtanH1)) = q11EdgeS002G000082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P06AtanDown ^ 2) 0 5 q11EdgeS002G000082P06AtanH1 q11EdgeS002G000082P06AtanH0 q11EdgeS002G000082P06AtanH1_exact hBridge33
theorem q11EdgeS002G000082P06AtanP0_exact : (q11EdgeS002G000082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_95a4a1543c2ec9dd : q11EdgeS002G000082P06AtanP1 = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanP1_exact : (q11EdgeS002G000082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P06AtanP1 = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95a4a1543c2ec9dd
  have hBridge2 : q11EdgeS002G000082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge10 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12326744237594710181041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P06AtanP0 * (q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12326744237594710181041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12326744237594710181041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P06AtanP0 * (q11EdgeS002G000082P06AtanDown ^ 2)) = q11EdgeS002G000082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06AtanDown ^ 2) 0 q11EdgeS002G000082P06AtanP0 q11EdgeS002G000082P06AtanP1 q11EdgeS002G000082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_db4addfc956e4087 : q11EdgeS002G000082P06AtanP2 = N3.frac (151948623499074392763018427020867818995843681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanP2_exact : (q11EdgeS002G000082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P06AtanP2 = N3.frac (151948623499074392763018427020867818995843681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db4addfc956e4087
  have hBridge2 : q11EdgeS002G000082P06AtanP1 = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_95a4a1543c2ec9dd
  have hBridge3 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge10 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12326744237594710181041 : Int) * (12326744237594710181041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (151948623499074392763018427020867818995843681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P06AtanP1 * (q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (151948623499074392763018427020867818995843681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (151948623499074392763018427020867818995843681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (151948623499074392763018427020867818995843681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P06AtanP1 * (q11EdgeS002G000082P06AtanDown ^ 2)) = q11EdgeS002G000082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06AtanDown ^ 2) 1 q11EdgeS002G000082P06AtanP1 q11EdgeS002G000082P06AtanP2 q11EdgeS002G000082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6278f1c75187f245 : q11EdgeS002G000082P06AtanP3 = N3.frac (1873031819127663439215877181020309295488974568639565411354045851921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanP3_exact : (q11EdgeS002G000082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P06AtanP3 = N3.frac (1873031819127663439215877181020309295488974568639565411354045851921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6278f1c75187f245
  have hBridge2 : q11EdgeS002G000082P06AtanP2 = N3.frac (151948623499074392763018427020867818995843681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_db4addfc956e4087
  have hBridge3 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge10 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (151948623499074392763018427020867818995843681 : Int) * (12326744237594710181041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1873031819127663439215877181020309295488974568639565411354045851921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P06AtanP2 * (q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (1873031819127663439215877181020309295488974568639565411354045851921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1873031819127663439215877181020309295488974568639565411354045851921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1873031819127663439215877181020309295488974568639565411354045851921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P06AtanP2 * (q11EdgeS002G000082P06AtanDown ^ 2)) = q11EdgeS002G000082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06AtanDown ^ 2) 2 q11EdgeS002G000082P06AtanP2 q11EdgeS002G000082P06AtanP3 q11EdgeS002G000082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa9c7b33d806ec8c : q11EdgeS002G000082P06AtanP4 = N3.frac (23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanP4_exact : (q11EdgeS002G000082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P06AtanP4 = N3.frac (23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa9c7b33d806ec8c
  have hBridge2 : q11EdgeS002G000082P06AtanP3 = N3.frac (1873031819127663439215877181020309295488974568639565411354045851921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6278f1c75187f245
  have hBridge3 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge10 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1873031819127663439215877181020309295488974568639565411354045851921 : Int) * (12326744237594710181041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P06AtanP3 * (q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P06AtanP3 * (q11EdgeS002G000082P06AtanDown ^ 2)) = q11EdgeS002G000082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06AtanDown ^ 2) 3 q11EdgeS002G000082P06AtanP3 q11EdgeS002G000082P06AtanP4 q11EdgeS002G000082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_049662ac20147e7a : q11EdgeS002G000082P06AtanP5 = N3.frac (284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanP5_exact : (q11EdgeS002G000082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P06AtanP5 = N3.frac (284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_049662ac20147e7a
  have hBridge2 : q11EdgeS002G000082P06AtanP4 = N3.frac (23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fa9c7b33d806ec8c
  have hBridge3 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge10 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23088384183263462758878880130669294405532456231235387094928099898662868374820752987629761 : Int) * (12326744237594710181041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P06AtanP4 * (q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P06AtanP4 * (q11EdgeS002G000082P06AtanDown ^ 2)) = q11EdgeS002G000082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06AtanDown ^ 2) 4 q11EdgeS002G000082P06AtanP4 q11EdgeS002G000082P06AtanP5 q11EdgeS002G000082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_349f238a78224c04 : q11EdgeS002G000082P06AtanP6 = N3.frac (3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanP6_exact : (q11EdgeS002G000082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P06AtanP6 = N3.frac (3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_349f238a78224c04
  have hBridge2 : q11EdgeS002G000082P06AtanP5 = N3.frac (284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_049662ac20147e7a
  have hBridge3 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (111025871929 : Int) * (111025871929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12326744237594710181041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P06AtanDown ^ 2) = (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanDown) := pow_two q11EdgeS002G000082P06AtanDown
  have hBridge10 : (q11EdgeS002G000082P06AtanDown ^ 2) = N3.frac (12326744237594710181041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284604606686415738553247131091274951898955219577249482780148532973513202088823201003279692151634593797789561201 : Int) * (12326744237594710181041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P06AtanP5 * (q11EdgeS002G000082P06AtanDown ^ 2)) = N3.frac (3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P06AtanP5 * (q11EdgeS002G000082P06AtanDown ^ 2)) = q11EdgeS002G000082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P06AtanDown ^ 2) 5 q11EdgeS002G000082P06AtanP5 q11EdgeS002G000082P06AtanP6 q11EdgeS002G000082P06AtanP5_exact hBridge19
def q11EdgeS002G000082P06AtanSeries : QI := ⟨((2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Rat) / (6435 * 2 ^ 520)), ((2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G000082P06AtanShifted : QI := ⟨((2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Rat) / (6435 * 2 ^ 520)), ((2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G000082P06AtanPositive : QI := ⟨((619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901 : Rat) / (122737884521484375 * 2 ^ 520)), ((619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G000082P06AtanValue : QI := ⟨((1616458018671 : Rat) / 1099511627776), ((1616458018673 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5a045238a543dd41 : q11EdgeS002G000082P06AtanSeries.lo = N3.frac (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6308c808def651e4 : q11EdgeS002G000082P06AtanSeries.hi = N3.frac (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanSeries_exact : atser q11EdgeS002G000082P06AtanRatio = q11EdgeS002G000082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P06AtanRatio q11EdgeS002G000082P06AtanDown q11EdgeS002G000082P06AtanUp q11EdgeS002G000082P06AtanH0 q11EdgeS002G000082P06AtanP6 q11EdgeS002G000082P06AtanSeries
    q11EdgeS002G000082P06AtanDown_exact q11EdgeS002G000082P06AtanUp_exact q11EdgeS002G000082P06AtanH0_exact q11EdgeS002G000082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P06AtanDown = N3.frac (111025871929) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P06AtanUp = N3.frac (55512935965) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082P06AtanH0 = N3.frac (1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_82fe3e3505fd1667
  have hBridge7 : q11EdgeS002G000082P06AtanP6 = N3.frac (3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_349f238a78224c04
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (111025871929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111025871929 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (111025871929 : Int) * (1273895664756003630661375724946994657201163010853267985219339494533427426260750193053175815693596320383079069698651699793699 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (141435376926108378131668918804914559123863582032846968338078251694039909037442142293383923599917333372277389011042968245273380895175371 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanH0) = N3.frac (141435376926108378131668918804914559123863582032846968338078251694039909037442142293383923599917333372277389011042968245273380895175371) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (111025871929 : Int) * (3508248195464684128564918693806550359052604445784265863544964614224264083537366349551118228560597457780995772974747474324466659390241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (389506314844807378700487633460864025665463426971539925729229831191700035823094193611216699082906243363315821220384672435464451116691362498444889 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanP6) = N3.frac (389506314844807378700487633460864025665463426971539925729229831191700035823094193611216699082906243363315821220384672435464451116691362498444889) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (389506314844807378700487633460864025665463426971539925729229831191700035823094193611216699082906243363315821220384672435464451116691362498444889 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (389506314844807378700487633460864025665463426971539925729229831191700035823094193611216699082906243363315821220384672435464451116691362498444889 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanP6) / (13 : Rat)) = N3.frac (389506314844807378700487633460864025665463426971539925729229831191700035823094193611216699082906243363315821220384672435464451116691362498444889) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((141435376926108378131668918804914559123863582032846968338078251694039909037442142293383923599917333372277389011042968245273380895175371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (389506314844807378700487633460864025665463426971539925729229831191700035823094193611216699082906243363315821220384672435464451116691362498444889 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanH0) - ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanP6) / (13 : Rat))) = N3.frac (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((141435376926108378131668918804914559123863582032846968338078251694039909037442142293383923599917333372277389011042968245273380895175371 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (389506314844807378700487633460864025665463426971539925729229831191700035823094193611216699082906243363315821220384672435464451116691362498444889 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2222803426647887378255074130074787522305105000557135234319454068369849397528891824779711342513833925540436981102851422859969444695357982271474319793200648506903 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanH0) + ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanP6) / (13 : Rat))) = N3.frac (2222803426647887378255074130074787522305105000557135234319454068369849397528891824779711342513833925540436981102851422859969444695357982271474319793200648506903) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55512935965 : Int) * 1099511627776 - (111025871929 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G000082P06AtanUp - q11EdgeS002G000082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2222803426647887378255074130074787522305105000557135234319454068369849397528891824779711342513833925540436981102851422859969444695357982271474319793200648506903 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanH0) + ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P06AtanUp - q11EdgeS002G000082P06AtanDown)) = N3.frac (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P06AtanSeries.lo = N3.frac (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a045238a543dd41
  have hBridge52 : q11EdgeS002G000082P06AtanSeries.hi = N3.frac (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6308c808def651e4
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanH0) - ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanP6) / (13 : Rat))) = q11EdgeS002G000082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanH0) + ((q11EdgeS002G000082P06AtanDown * q11EdgeS002G000082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P06AtanUp - q11EdgeS002G000082P06AtanDown)) = q11EdgeS002G000082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9f3fefff37b8d32f : q11EdgeS002G000082P06AtanShifted.lo = N3.frac (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fcb2779703a9e5a : q11EdgeS002G000082P06AtanShifted.hi = N3.frac (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanShifted_exact : atanS q11EdgeS002G000082P06AtanReduced = q11EdgeS002G000082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P06AtanReduced q11EdgeS002G000082P06AtanRatio q11EdgeS002G000082P06AtanIndex q11EdgeS002G000082P06AtanSeries q11EdgeS002G000082P06AtanShifted
    q11EdgeS002G000082P06AtanIndex_exact q11EdgeS002G000082P06AtanRatio_exact q11EdgeS002G000082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P06AtanSeries.lo = N3.frac (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a045238a543dd41
  have hBridge5 : q11EdgeS002G000082P06AtanSeries.hi = N3.frac (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6308c808def651e4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P06AtanSeries.lo) = N3.frac (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P06AtanSeries.hi) = N3.frac (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P06AtanShifted.lo = N3.frac (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f3fefff37b8d32f
  have hBridge17 : q11EdgeS002G000082P06AtanShifted.hi = N3.frac (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fcb2779703a9e5a
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P06AtanSeries.lo) = q11EdgeS002G000082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P06AtanSeries.hi) = q11EdgeS002G000082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0c64696f77329266 : q11EdgeS002G000082P06AtanPositive.lo = N3.frac (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_291c9ebaca59f5e9 : q11EdgeS002G000082P06AtanPositive.hi = N3.frac (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P06AtanPositive_exact : atanP q11EdgeS002G000082P06AtanMagnitude = q11EdgeS002G000082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P06AtanMagnitude q11EdgeS002G000082P06AtanReduced q11EdgeS002G000082P06AtanShifted q11EdgeS002G000082P06AtanPositive
    q11EdgeS002G000082P06AtanReduced_exact q11EdgeS002G000082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P06AtanMagnitude = N3.frac (109531568824435536681) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (109531568824435536681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98471351155685536680 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P06AtanShifted.lo = N3.frac (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f3fefff37b8d32f
  have hBridge24 : q11EdgeS002G000082P06AtanShifted.hi = N3.frac (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0fcb2779703a9e5a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2222803426667975830176357540083728100478824025734627463367503157725628072564081091919016534279308095313650551937264909161735696313690189994970539909146625789463 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P06AtanShifted.hi) = N3.frac (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2222803426647501767003377770769874039547978745171726425526752243843377459996012041744246479262158821008344903921921740196961263869646872464868795344327188066793 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P06AtanShifted.lo) = N3.frac (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P06AtanPositive.lo = N3.frac (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c64696f77329266
  have hBridge46 : q11EdgeS002G000082P06AtanPositive.hi = N3.frac (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_291c9ebaca59f5e9
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P06AtanShifted.hi) = q11EdgeS002G000082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P06AtanShifted.lo) = q11EdgeS002G000082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P06AtanValue_exact : atanI q11EdgeS002G000082P06AtanArgument = q11EdgeS002G000082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P06AtanArgument q11EdgeS002G000082P06AtanMagnitude q11EdgeS002G000082P06AtanPositive q11EdgeS002G000082P06AtanValue
    q11EdgeS002G000082P06AtanMagnitude_exact q11EdgeS002G000082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P06AtanArgument = N3.frac (109531568824435536681) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (109531568824435536681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109531568824435536681 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P06AtanPositive.lo = N3.frac (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c64696f77329266
  have hBridge10 : q11EdgeS002G000082P06AtanPositive.hi = N3.frac (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_291c9ebaca59f5e9
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1616458018671 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 84305772833200273204504345598739963104436575347979151240908874530147325510106337242771929483979007981140185949549398515696393333656897403013741918447002468587535535676850176 rfl
  have hInt13 : (619356902901638874264305258447755497034292496934270711572006417153634386179011779669146129505153149543569789699593663076975291726529827354352674943919740557468271070018624901 : Int) * 1099511627776 < ((1616458018671 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 336979598403033185466193168382972047785845255977763287165590724543825094087175277970704931398364857044178930297667582623189867583798552682949639582305688731412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P06AtanPositive.lo) = N3.frac (1616458018671) 1099511627776 := root129_rdn_cert (1616458018671 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1616458018673 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92392629226416327725521045380333594201388578066421394836132324659955321814592412752223373321080791628833657771258007659850003674508400858420960487324253283696921888300204031 rfl
  have hInt17 : (619356902902029386030422682490861676170961972674095444375800762137179804695966248988955422889324808365511686638575373875581624254711928906052770016604312381160684107893482107 : Int) * 1099511627776 ≤ (1616458018673 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 328892742009817130945176468601378416688893253259321043570367274414017097782689202461253487561263073396485458475958973479036257242947049227542421013428437916303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G000082P06AtanPositive.hi) = N3.frac (1616458018673) 1099511627776 := root129_rup_cert (1616458018673 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P06AtanValue.lo = N3.frac (1616458018671) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082P06AtanValue.hi = N3.frac (1616458018673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1616458018671 : Int) * 1099511627776 = (1616458018671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P06AtanPositive.lo) = q11EdgeS002G000082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1616458018673 : Int) * 1099511627776 = (1616458018673 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P06AtanPositive.hi) = q11EdgeS002G000082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P06 : EV := ⟨⟨((-196711670251 : Rat) / 274877906944), ((-393423340501 : Rat) / 549755813888)⟩, ⟨((745821862031 : Rat) / 2199023255552), ((745821862033 : Rat) / 2199023255552)⟩, ⟨((1616458018671 : Rat) / 1099511627776), ((1616458018673 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G000082P06AtU_exact : edge q11EdgeS002G000082P06U q11EdgeS002G000082Y = q11EdgeS002G000082P06 := by
  refine q11Edge082_exact q11EdgeS002G000082P06U q11EdgeS002G000082Y q11EdgeS002G000082P06LogArgument q11EdgeS002G000082P06AtanArgument q11EdgeS002G000082P06LogValue q11EdgeS002G000082P06AtanValue q11EdgeS002G000082P06
    q11EdgeS002G000082P06LogArgument_exact q11EdgeS002G000082P06AtanArgument_exact q11EdgeS002G000082P06LogValue_exact q11EdgeS002G000082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P06U = N3.frac (109531568824435536681) (78423583877207845000) := rfl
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
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (109531568824435536681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109531568824435536681 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P06LogValue.lo = N3.frac (745821862031) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082P06LogValue.hi = N3.frac (745821862033) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (745821862031 : Int) * (2199023255552 : Int) = (745821862031 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.lo) = N3.frac (745821862031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (745821862033 : Int) * (2199023255552 : Int) = (745821862033 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.hi) = N3.frac (745821862033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P06AtanValue.lo = N3.frac (1616458018671) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082P06AtanValue.hi = N3.frac (1616458018673) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((745821862031 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453201393521 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1453201393521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (109531568824435536681 : Int) * (-1453201393521 : Int) * (172455284729712933923654205440000 : Int) = (-159171428450211041701062711243801 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.lo) - (1 : Rat))) = N3.frac (-159171428450211041701062711243801) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1616458018671 : Int) * (1077845529560705837022838784 : Int) = (223479719236220144915390625 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P06AtanValue.lo) = N3.frac (223479719236220144915390625) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-159171428450211041701062711243801 : Int) * 1077845529560705837022838784 + (223479719236220144915390625 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (-123414673372415818514600211243801 : Int) * 172455284729712933923654205440000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P06AtanValue.lo)) = N3.frac (-123414673372415818514600211243801) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((745821862033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1453201393519 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1453201393519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (109531568824435536681 : Int) * (-1453201393519 : Int) * (172455284729712933923654205440000 : Int) = (-159171428449991978563413840170439 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.hi) - (1 : Rat))) = N3.frac (-159171428449991978563413840170439) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (1616458018673 : Int) * (1077845529560705837022838784 : Int) = (223479719236496650357109375 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P06AtanValue.hi) = N3.frac (223479719236496650357109375) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-159171428449991978563413840170439 : Int) * 1077845529560705837022838784 + (223479719236496650357109375 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (-123414673372152514506276340170439 : Int) * 172455284729712933923654205440000 * 1077845529560705837022838784 := rfl
  have hBridge77 : ((q11EdgeS002G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P06AtanValue.hi)) = N3.frac (-123414673372152514506276340170439) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-786846681004 : Int) * 172455284729712933923654205440000 ≤ (-123414673372415818514600211243801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26145206998993991305666362343424 rfl
  have hInt80 : (-123414673372415818514600211243801 : Int) * 1099511627776 < ((-786846681004 : Int)+1) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146310077730718942617987843096575 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P06AtanValue.lo))) = N3.frac (-786846681004) 1099511627776 := root129_rdn_cert (-786846681004 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-786846681002 : Int)-1) * 172455284729712933923654205440000 < (-123414673372152514506276340170439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143195741061405994651825089806335 rfl
  have hInt84 : (-123414673372152514506276340170439 : Int) * 1099511627776 ≤ (-786846681002 : Int) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29259543668306939271829115633664 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P06AtanValue.hi))) = N3.frac (-786846681002) 1099511627776 := root129_rup_cert (-786846681002 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P06.g.lo = N3.frac (-196711670251) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-786846681004 : Int) * 274877906944 = (-196711670251 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P06AtanValue.lo))) = q11EdgeS002G000082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P06.g.hi = N3.frac (-393423340501) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-786846681002 : Int) * 549755813888 = (-393423340501 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P06AtanValue.hi))) = q11EdgeS002G000082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P06.l.lo = N3.frac (745821862031) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (745821862031 : Int) * 2199023255552 = (745821862031 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.lo) = q11EdgeS002G000082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P06.l.hi = N3.frac (745821862033) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (745821862033 : Int) * 2199023255552 = (745821862033 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P06LogValue.hi) = q11EdgeS002G000082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P06.a.lo = N3.frac (1616458018671) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1616458018671 : Int) * 1099511627776 = (1616458018671 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082P06AtanValue.lo = q11EdgeS002G000082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P06.a.hi = N3.frac (1616458018673) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1616458018673 : Int) * 1099511627776 = (1616458018673 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G000082P06AtanValue.hi = q11EdgeS002G000082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P06_exact : edge (q11EdgeS002G000082X - pinnedEdge 6) q11EdgeS002G000082Y = q11EdgeS002G000082P06 := by
  rw [q11EdgeS002G000082P06U_exact]
  exact q11EdgeS002G000082P06AtU_exact

end Li2Lean.P0.Q11Data
end
