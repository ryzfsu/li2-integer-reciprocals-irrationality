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
def q11EdgeS002G000082F03U : Rat := ((462437696271870839181 : Rat) / 78423583877207845000)
def q11EdgeS002G000082F03LogArgument : Rat := ((213970951348115194719536649648981164750761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082F03AtanArgument : Rat := ((462437696271870839181 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082F03U_exact : q11EdgeS002G000082X + frequencyEdge 3 = q11EdgeS002G000082F03U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 2 + (7 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (462437696271870839181 : Int) * 78423583877207845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G000082X + frequencyEdge 3) = N3.frac (462437696271870839181) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082F03U = N3.frac (462437696271870839181) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (462437696271870839181 : Int) * 78423583877207845000 = (462437696271870839181 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X + frequencyEdge 3) = q11EdgeS002G000082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082F03LogArgument_exact : q11EdgeS002G000082F03U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082F03LogArgument := by
  have hBridge1 : q11EdgeS002G000082F03U = N3.frac (462437696271870839181) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462437696271870839181 : Int) * (462437696271870839181 : Int) * (6150258508145454250710873329544025000000 : Int) = (213848622933235065034810087148981164750761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082F03U * q11EdgeS002G000082F03U) = N3.frac (213848622933235065034810087148981164750761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03U ^ 2) = (q11EdgeS002G000082F03U * q11EdgeS002G000082F03U) := pow_two q11EdgeS002G000082F03U
  have hBridge8 : (q11EdgeS002G000082F03U ^ 2) = N3.frac (213848622933235065034810087148981164750761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((213848622933235065034810087148981164750761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (213970951348115194719536649648981164750761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082F03U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (213970951348115194719536649648981164750761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082F03LogArgument = N3.frac (213970951348115194719536649648981164750761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213970951348115194719536649648981164750761 : Int) * 6150258508145454250710873329544025000000 = (213970951348115194719536649648981164750761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082F03U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082F03AtanArgument_exact : q11EdgeS002G000082F03U / q11EdgeS002G000082Y = q11EdgeS002G000082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G000082F03U = N3.frac (462437696271870839181) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (462437696271870839181 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (462437696271870839181 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082F03U / q11EdgeS002G000082Y) = N3.frac (462437696271870839181) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082F03AtanArgument = N3.frac (462437696271870839181) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (462437696271870839181 : Int) * 11060217668750000000 = (462437696271870839181 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082F03U / q11EdgeS002G000082Y) = q11EdgeS002G000082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082F03LogK : Int := 5
def q11EdgeS002G000082F03LogDown : Rat := ((1195394615841 : Rat) / 1099511627776)
def q11EdgeS002G000082F03LogUp : Rat := ((597697307921 : Rat) / 549755813888)
def q11EdgeS002G000082F03LogY : Rat := ((95882988065 : Rat) / 2294906243617)
theorem q11EdgeS002G000082F03LogK_exact : logRed q11EdgeS002G000082F03LogArgument = q11EdgeS002G000082F03LogK := by
  have hBridge1 : q11EdgeS002G000082F03LogArgument = N3.frac (213970951348115194719536649648981164750761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2995930375196610087738972355021517010841 : Int) * 213970951348115194719536649648981164750761 + (-104230102150101955839232977650404049715660 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082F03LogArgument.num = (213970951348115194719536649648981164750761 : Int) ∧ q11EdgeS002G000082F03LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (2995930375196610087738972355021517010841) (-104230102150101955839232977650404049715660) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 213970951348115194719536649648981164750761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213970951348115194719536649648981164750761 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213970951348115194719536649648981164750761 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (213970951348115194719536649648981164750761 : Int) * 1 * (196808272260654536022747946545408800000000 : Int) = (213970951348115194719536649648981164750761 : Int) * 6150258508145454250710873329544025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082F03LogArgument / pow2z (5 : Int)) = N3.frac (213970951348115194719536649648981164750761) (196808272260654536022747946545408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (196808272260654536022747946545408800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196808272260654536022747946545408799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213970951348115194719536649648981164750761 : Int) * 3 ≤ (4 : Int) * 196808272260654536022747946545408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145320234998272559932381837234691705747717 rfl
  have hBridge42 : (q11EdgeS002G000082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (196808272260654536022747946545408800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196808272260654536022747946545408799999999 rfl
  have hInt45 : (2 : Int) * 196808272260654536022747946545408800000000 ≤ (213970951348115194719536649648981164750761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248296309523036512113114055856125894252283 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G000082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G000082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213970951348115194719536649648981164750761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G000082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G000082F03LogDown_exact : rdn (q11EdgeS002G000082F03LogArgument / pow2z q11EdgeS002G000082F03LogK) = q11EdgeS002G000082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogArgument = N3.frac (213970951348115194719536649648981164750761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196808272260654536022747946545408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213970951348115194719536649648981164750761 : Int) * 1 * (196808272260654536022747946545408800000000 : Int) = (213970951348115194719536649648981164750761 : Int) * 6150258508145454250710873329544025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F03LogArgument / pow2z q11EdgeS002G000082F03LogK) = N3.frac (213970951348115194719536649648981164750761) (196808272260654536022747946545408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196808272260654536022747946545408800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195394615841 : Int) * 196808272260654536022747946545408800000000 ≤ (213970951348115194719536649648981164750761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189373667510063846220143936772859644737536 rfl
  have hInt18 : (213970951348115194719536649648981164750761 : Int) * 1099511627776 < ((1195394615841 : Int)+1) * 196808272260654536022747946545408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7434604750590689802604009772549155262463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082F03LogArgument / pow2z q11EdgeS002G000082F03LogK)) = N3.frac (1195394615841) 1099511627776 := root129_rdn_cert (1195394615841 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F03LogDown = N3.frac (1195394615841) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195394615841 : Int) * 1099511627776 = (1195394615841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082F03LogArgument / pow2z q11EdgeS002G000082F03LogK)) = q11EdgeS002G000082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F03LogUp_exact : rup (q11EdgeS002G000082F03LogArgument / pow2z q11EdgeS002G000082F03LogK) = q11EdgeS002G000082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogArgument = N3.frac (213970951348115194719536649648981164750761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196808272260654536022747946545408800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213970951348115194719536649648981164750761 : Int) * 1 * (196808272260654536022747946545408800000000 : Int) = (213970951348115194719536649648981164750761 : Int) * 6150258508145454250710873329544025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F03LogArgument / pow2z q11EdgeS002G000082F03LogK) = N3.frac (213970951348115194719536649648981164750761) (196808272260654536022747946545408800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196808272260654536022747946545408800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195394615842 : Int)-1) * 196808272260654536022747946545408800000000 < (213970951348115194719536649648981164750761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189373667510063846220143936772859644737535 rfl
  have hInt18 : (213970951348115194719536649648981164750761 : Int) * 1099511627776 ≤ (1195394615842 : Int) * 196808272260654536022747946545408800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7434604750590689802604009772549155262464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082F03LogArgument / pow2z q11EdgeS002G000082F03LogK)) = N3.frac (1195394615842) 1099511627776 := root129_rup_cert (1195394615842 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082F03LogUp = N3.frac (597697307921) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195394615842 : Int) * 549755813888 = (597697307921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082F03LogArgument / pow2z q11EdgeS002G000082F03LogK)) = q11EdgeS002G000082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082F03LogY_exact : logCoordinate q11EdgeS002G000082F03LogDown = q11EdgeS002G000082F03LogY := by
  have hBridge1 : q11EdgeS002G000082F03LogDown = N3.frac (1195394615841) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1195394615841 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (95882988065 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082F03LogDown - (1 : Rat)) = N3.frac (95882988065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1195394615841 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2294906243617 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082F03LogDown + (1 : Rat)) = N3.frac (2294906243617) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95882988065 : Int) * 1099511627776 * (2294906243617 : Int) = (95882988065 : Int) * 1099511627776 * (2294906243617 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082F03LogDown - (1 : Rat)) / (q11EdgeS002G000082F03LogDown + (1 : Rat))) = N3.frac (95882988065) (2294906243617) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082F03LogDown = ((q11EdgeS002G000082F03LogDown - (1 : Rat)) / (q11EdgeS002G000082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082F03LogDown = N3.frac (95882988065) (2294906243617) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt23 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95882988065 : Int) * 2294906243617 = (95882988065 : Int) * 2294906243617 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082F03LogDown = q11EdgeS002G000082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082F03LogH0 : Rat := ((2809542509637455894113691832524876573683301983089086188211489260563415606797814037843996055686458298366813017749577427002091132 : Rat) / 2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157)
def q11EdgeS002G000082F03LogH1 : Rat := ((177904429299053605516219214712070367164860089598829764408291040913920785614233181050038394577691373511 : Rat) / 533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813)
def q11EdgeS002G000082F03LogH2 : Rat := ((101359586813093736216110511196269961480876253394827170414973470201268670205792 : Rat) / 506165946981959411152854644095916403666236060109617589472607737395369797184585)
def q11EdgeS002G000082F03LogH3 : Rat := ((2749698483049134568018445240073046858011611598829679 : Rat) / 19221754434769394868464672712850311627233057041849653)
def q11EdgeS002G000082F03LogH4 : Rat := ((58015283263517639277667604 : Rat) / 521392872032236645971026211)
def q11EdgeS002G000082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F03LogP1 : Rat := ((9193547400272932444225 : Rat) / 5266594666992289353242689)
def q11EdgeS002G000082F03LogP2 : Rat := ((84521313801065194726035279649110632735850625 : Rat) / 27737019386391623186817709542352542030639331950721)
def q11EdgeS002G000082F03LogP3 : Rat := ((777050704763435646968868306531506358019247565597157009865743890625 : Rat) / 146079638378631864690578540864622338720414447362082998404792997805301528769)
def q11EdgeS002G000082F03LogP4 : Rat := ((7143852486658133755395800441990840735235103168917393443116797179135103044166142312890625 : Rat) / 769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841)
def q11EdgeS002G000082F03LogP5 : Rat := ((65677346456649209396137745772220898762167666614262676091656145842110716796680651674047095301571433006337890625 : Rat) / 4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449)
def q11EdgeS002G000082F03LogP6 : Rat := ((603807797773352030454543154409964147268983679771406126907783163732642972931190082696626133115477775548111302570808765404511962890625 : Rat) / 21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361)
theorem q11EdgeS002G000082F03LogH6_exact : hsum (q11EdgeS002G000082F03LogY ^ 2) 6 0 = q11EdgeS002G000082F03LogH6 := by
  have hBridge1 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt2 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge6 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge8 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082F03LogH5_exact : hsum (q11EdgeS002G000082F03LogY ^ 2) 5 1 = q11EdgeS002G000082F03LogH5 := by
  have hBridge1 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt2 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge6 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge8 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9193547400272932444225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5266594666992289353242689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH6)) = q11EdgeS002G000082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 5 0 q11EdgeS002G000082F03LogH6 q11EdgeS002G000082F03LogH5 q11EdgeS002G000082F03LogH6_exact hBridge32
theorem q11EdgeS002G000082F03LogH4_exact : hsum (q11EdgeS002G000082F03LogY ^ 2) 4 2 = q11EdgeS002G000082F03LogH4 := by
  have hBridge1 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt2 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge6 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge8 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogH4 = N3.frac (58015283263517639277667604) (521392872032236645971026211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57932541336915182885669579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9193547400272932444225 : Int) * (1 : Int) * (57932541336915182885669579 : Int) = (9193547400272932444225 : Int) * 5266594666992289353242689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH5) = N3.frac (9193547400272932444225) (57932541336915182885669579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57932541336915182885669579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521392872032236645971026211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57932541336915182885669579 + (9193547400272932444225 : Int) * 9) * (521392872032236645971026211 : Int) = (58015283263517639277667604 : Int) * 9 * 57932541336915182885669579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH5)) = N3.frac (58015283263517639277667604) (521392872032236645971026211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521392872032236645971026211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521392872032236645971026211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58015283263517639277667604 : Int) * 521392872032236645971026211 = (58015283263517639277667604 : Int) * 521392872032236645971026211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH5)) = q11EdgeS002G000082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 4 1 q11EdgeS002G000082F03LogH5 q11EdgeS002G000082F03LogH4 q11EdgeS002G000082F03LogH5_exact hBridge32
theorem q11EdgeS002G000082F03LogH3_exact : hsum (q11EdgeS002G000082F03LogY ^ 2) 3 3 = q11EdgeS002G000082F03LogH3 := by
  have hBridge1 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt2 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge6 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge8 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogH3 = N3.frac (2749698483049134568018445240073046858011611598829679) (19221754434769394868464672712850311627233057041849653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F03LogH4 = N3.frac (58015283263517639277667604) (521392872032236645971026211) := rfl
  have hInt19 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521392872032236645971026211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2745964919252770695494953244692901661033293863121379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9193547400272932444225 : Int) * (58015283263517639277667604 : Int) * (2745964919252770695494953244692901661033293863121379 : Int) = (533366256623410360498856482877885282616819386900 : Int) * 5266594666992289353242689 * 521392872032236645971026211 := rfl
  have hBridge23 : ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH4) = N3.frac (533366256623410360498856482877885282616819386900) (2745964919252770695494953244692901661033293863121379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2745964919252770695494953244692901661033293863121379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19221754434769394868464672712850311627233057041849653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2745964919252770695494953244692901661033293863121379 + (533366256623410360498856482877885282616819386900 : Int) * 7) * (19221754434769394868464672712850311627233057041849653 : Int) = (2749698483049134568018445240073046858011611598829679 : Int) * 7 * 2745964919252770695494953244692901661033293863121379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH4)) = N3.frac (2749698483049134568018445240073046858011611598829679) (19221754434769394868464672712850311627233057041849653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19221754434769394868464672712850311627233057041849653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19221754434769394868464672712850311627233057041849653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2749698483049134568018445240073046858011611598829679 : Int) * 19221754434769394868464672712850311627233057041849653 = (2749698483049134568018445240073046858011611598829679 : Int) * 19221754434769394868464672712850311627233057041849653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH4)) = q11EdgeS002G000082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 3 2 q11EdgeS002G000082F03LogH4 q11EdgeS002G000082F03LogH3 q11EdgeS002G000082F03LogH4_exact hBridge32
theorem q11EdgeS002G000082F03LogH2_exact : hsum (q11EdgeS002G000082F03LogY ^ 2) 2 4 = q11EdgeS002G000082F03LogH2 := by
  have hBridge1 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt2 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge6 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge8 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogH2 = N3.frac (101359586813093736216110511196269961480876253394827170414973470201268670205792) (506165946981959411152854644095916403666236060109617589472607737395369797184585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F03LogH3 = N3.frac (2749698483049134568018445240073046858011611598829679) (19221754434769394868464672712850311627233057041849653) := rfl
  have hInt19 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19221754434769394868464672712850311627233057041849653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101233189396391882230570928819183280733247212021923517894521547479073959436917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9193547400272932444225 : Int) * (2749698483049134568018445240073046858011611598829679 : Int) * (101233189396391882230570928819183280733247212021923517894521547479073959436917 : Int) = (25279483340370797107916475417336149525808274580730504090384544438942153775 : Int) * 5266594666992289353242689 * 19221754434769394868464672712850311627233057041849653 := rfl
  have hBridge23 : ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH3) = N3.frac (25279483340370797107916475417336149525808274580730504090384544438942153775) (101233189396391882230570928819183280733247212021923517894521547479073959436917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101233189396391882230570928819183280733247212021923517894521547479073959436917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (506165946981959411152854644095916403666236060109617589472607737395369797184585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101233189396391882230570928819183280733247212021923517894521547479073959436917 + (25279483340370797107916475417336149525808274580730504090384544438942153775 : Int) * 5) * (506165946981959411152854644095916403666236060109617589472607737395369797184585 : Int) = (101359586813093736216110511196269961480876253394827170414973470201268670205792 : Int) * 5 * 101233189396391882230570928819183280733247212021923517894521547479073959436917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH3)) = N3.frac (101359586813093736216110511196269961480876253394827170414973470201268670205792) (506165946981959411152854644095916403666236060109617589472607737395369797184585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (506165946981959411152854644095916403666236060109617589472607737395369797184585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (506165946981959411152854644095916403666236060109617589472607737395369797184585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101359586813093736216110511196269961480876253394827170414973470201268670205792 : Int) * 506165946981959411152854644095916403666236060109617589472607737395369797184585 = (101359586813093736216110511196269961480876253394827170414973470201268670205792 : Int) * 506165946981959411152854644095916403666236060109617589472607737395369797184585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH3)) = q11EdgeS002G000082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 2 3 q11EdgeS002G000082F03LogH3 q11EdgeS002G000082F03LogH2 q11EdgeS002G000082F03LogH3_exact hBridge32
theorem q11EdgeS002G000082F03LogH1_exact : hsum (q11EdgeS002G000082F03LogY ^ 2) 1 5 = q11EdgeS002G000082F03LogH1 := by
  have hBridge1 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt2 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge6 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge8 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogH1 = N3.frac (177904429299053605516219214712070367164860089598829764408291040913920785614233181050038394577691373511) (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F03LogH2 = N3.frac (101359586813093736216110511196269961480876253394827170414973470201268670205792) (506165946981959411152854644095916403666236060109617589472607737395369797184585) := rfl
  have hInt19 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (506165946981959411152854644095916403666236060109617589472607737395369797184585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9193547400272932444225 : Int) * (101359586813093736216110511196269961480876253394827170414973470201268670205792 : Int) * (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 : Int) = (186370833167651304864088475996127807742824443681935332490349380326130075286495793479196448862390240 : Int) * 5266594666992289353242689 * 506165946981959411152854644095916403666236060109617589472607737395369797184585 := rfl
  have hBridge23 : ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH2) = N3.frac (186370833167651304864088475996127807742824443681935332490349380326130075286495793479196448862390240) (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 + (186370833167651304864088475996127807742824443681935332490349380326130075286495793479196448862390240 : Int) * 3) * (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 : Int) = (177904429299053605516219214712070367164860089598829764408291040913920785614233181050038394577691373511 : Int) * 3 * 533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH2)) = N3.frac (177904429299053605516219214712070367164860089598829764408291040913920785614233181050038394577691373511) (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177904429299053605516219214712070367164860089598829764408291040913920785614233181050038394577691373511 : Int) * 533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 = (177904429299053605516219214712070367164860089598829764408291040913920785614233181050038394577691373511 : Int) * 533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH2)) = q11EdgeS002G000082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 1 4 q11EdgeS002G000082F03LogH2 q11EdgeS002G000082F03LogH1 q11EdgeS002G000082F03LogH2_exact hBridge32
theorem q11EdgeS002G000082F03LogH0_exact : hsum (q11EdgeS002G000082F03LogY ^ 2) 0 6 = q11EdgeS002G000082F03LogH0 := by
  have hBridge1 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt2 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge6 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge8 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082F03LogH0 = N3.frac (2809542509637455894113691832524876573683301983089086188211489260563415606797814037843996055686458298366813017749577427002091132) (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082F03LogH1 = N3.frac (177904429299053605516219214712070367164860089598829764408291040913920785614233181050038394577691373511) (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813) := rfl
  have hInt19 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9193547400272932444225 : Int) * (177904429299053605516219214712070367164860089598829764408291040913920785614233181050038394577691373511 : Int) * (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 : Int) = (1635572803479353988181307223279036925817820293015586871402817744937105847041496742482034632422992556006667214630054649923975 : Int) * 5266594666992289353242689 * 533154175397657862634065378708222718071351795465443487227402074600783966616840055769677594386486949813 := rfl
  have hBridge23 : ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH1) = N3.frac (1635572803479353988181307223279036925817820293015586871402817744937105847041496742482034632422992556006667214630054649923975) (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 + (1635572803479353988181307223279036925817820293015586871402817744937105847041496742482034632422992556006667214630054649923975 : Int) * 1) * (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 : Int) = (2809542509637455894113691832524876573683301983089086188211489260563415606797814037843996055686458298366813017749577427002091132 : Int) * 1 * 2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH1)) = N3.frac (2809542509637455894113691832524876573683301983089086188211489260563415606797814037843996055686458298366813017749577427002091132) (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2809542509637455894113691832524876573683301983089086188211489260563415606797814037843996055686458298366813017749577427002091132 : Int) * 2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 = (2809542509637455894113691832524876573683301983089086188211489260563415606797814037843996055686458298366813017749577427002091132 : Int) * 2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082F03LogY ^ 2) * q11EdgeS002G000082F03LogH1)) = q11EdgeS002G000082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 0 5 q11EdgeS002G000082F03LogH1 q11EdgeS002G000082F03LogH0 q11EdgeS002G000082F03LogH1_exact hBridge32
theorem q11EdgeS002G000082F03LogP0_exact : (q11EdgeS002G000082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F03LogP0 := by
  have hBridge1 : q11EdgeS002G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082F03LogP1_exact : (q11EdgeS002G000082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F03LogP1 := by
  have hBridge1 : q11EdgeS002G000082F03LogP1 = N3.frac (9193547400272932444225) (5266594666992289353242689) := rfl
  have hBridge2 : q11EdgeS002G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt4 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge8 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge10 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9193547400272932444225 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 1 * 5266594666992289353242689 := rfl
  have hBridge15 : (q11EdgeS002G000082F03LogP0 * (q11EdgeS002G000082F03LogY ^ 2)) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9193547400272932444225 : Int) * 5266594666992289353242689 = (9193547400272932444225 : Int) * 5266594666992289353242689 := rfl
  have hBridge19 : (q11EdgeS002G000082F03LogP0 * (q11EdgeS002G000082F03LogY ^ 2)) = q11EdgeS002G000082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 0 q11EdgeS002G000082F03LogP0 q11EdgeS002G000082F03LogP1 q11EdgeS002G000082F03LogP0_exact hBridge19
theorem q11EdgeS002G000082F03LogP2_exact : (q11EdgeS002G000082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F03LogP2 := by
  have hBridge1 : q11EdgeS002G000082F03LogP2 = N3.frac (84521313801065194726035279649110632735850625) (27737019386391623186817709542352542030639331950721) := rfl
  have hBridge2 : q11EdgeS002G000082F03LogP1 = N3.frac (9193547400272932444225) (5266594666992289353242689) := rfl
  have hBridge3 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt4 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge8 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge10 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge9.trans hBridge8
  have hInt11 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27737019386391623186817709542352542030639331950721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9193547400272932444225 : Int) * (9193547400272932444225 : Int) * (27737019386391623186817709542352542030639331950721 : Int) = (84521313801065194726035279649110632735850625 : Int) * 5266594666992289353242689 * 5266594666992289353242689 := rfl
  have hBridge15 : (q11EdgeS002G000082F03LogP1 * (q11EdgeS002G000082F03LogY ^ 2)) = N3.frac (84521313801065194726035279649110632735850625) (27737019386391623186817709542352542030639331950721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27737019386391623186817709542352542030639331950721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27737019386391623186817709542352542030639331950721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84521313801065194726035279649110632735850625 : Int) * 27737019386391623186817709542352542030639331950721 = (84521313801065194726035279649110632735850625 : Int) * 27737019386391623186817709542352542030639331950721 := rfl
  have hBridge19 : (q11EdgeS002G000082F03LogP1 * (q11EdgeS002G000082F03LogY ^ 2)) = q11EdgeS002G000082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 1 q11EdgeS002G000082F03LogP1 q11EdgeS002G000082F03LogP2 q11EdgeS002G000082F03LogP1_exact hBridge19
theorem q11EdgeS002G000082F03LogP3_exact : (q11EdgeS002G000082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F03LogP3 := by
  have hBridge1 : q11EdgeS002G000082F03LogP3 = N3.frac (777050704763435646968868306531506358019247565597157009865743890625) (146079638378631864690578540864622338720414447362082998404792997805301528769) := rfl
  have hBridge2 : q11EdgeS002G000082F03LogP2 = N3.frac (84521313801065194726035279649110632735850625) (27737019386391623186817709542352542030639331950721) := rfl
  have hBridge3 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt4 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge8 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge10 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge9.trans hBridge8
  have hInt11 : (27737019386391623186817709542352542030639331950721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146079638378631864690578540864622338720414447362082998404792997805301528769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84521313801065194726035279649110632735850625 : Int) * (9193547400272932444225 : Int) * (146079638378631864690578540864622338720414447362082998404792997805301528769 : Int) = (777050704763435646968868306531506358019247565597157009865743890625 : Int) * 27737019386391623186817709542352542030639331950721 * 5266594666992289353242689 := rfl
  have hBridge15 : (q11EdgeS002G000082F03LogP2 * (q11EdgeS002G000082F03LogY ^ 2)) = N3.frac (777050704763435646968868306531506358019247565597157009865743890625) (146079638378631864690578540864622338720414447362082998404792997805301528769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146079638378631864690578540864622338720414447362082998404792997805301528769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146079638378631864690578540864622338720414447362082998404792997805301528769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (777050704763435646968868306531506358019247565597157009865743890625 : Int) * 146079638378631864690578540864622338720414447362082998404792997805301528769 = (777050704763435646968868306531506358019247565597157009865743890625 : Int) * 146079638378631864690578540864622338720414447362082998404792997805301528769 := rfl
  have hBridge19 : (q11EdgeS002G000082F03LogP2 * (q11EdgeS002G000082F03LogY ^ 2)) = q11EdgeS002G000082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 2 q11EdgeS002G000082F03LogP2 q11EdgeS002G000082F03LogP3 q11EdgeS002G000082F03LogP2_exact hBridge19
theorem q11EdgeS002G000082F03LogP4_exact : (q11EdgeS002G000082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F03LogP4 := by
  have hBridge1 : q11EdgeS002G000082F03LogP4 = N3.frac (7143852486658133755395800441990840735235103168917393443116797179135103044166142312890625) (769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841) := rfl
  have hBridge2 : q11EdgeS002G000082F03LogP3 = N3.frac (777050704763435646968868306531506358019247565597157009865743890625) (146079638378631864690578540864622338720414447362082998404792997805301528769) := rfl
  have hBridge3 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt4 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge8 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge10 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge9.trans hBridge8
  have hInt11 : (146079638378631864690578540864622338720414447362082998404792997805301528769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (777050704763435646968868306531506358019247565597157009865743890625 : Int) * (9193547400272932444225 : Int) * (769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841 : Int) = (7143852486658133755395800441990840735235103168917393443116797179135103044166142312890625 : Int) * 146079638378631864690578540864622338720414447362082998404792997805301528769 * 5266594666992289353242689 := rfl
  have hBridge15 : (q11EdgeS002G000082F03LogP3 * (q11EdgeS002G000082F03LogY ^ 2)) = N3.frac (7143852486658133755395800441990840735235103168917393443116797179135103044166142312890625) (769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7143852486658133755395800441990840735235103168917393443116797179135103044166142312890625 : Int) * 769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841 = (7143852486658133755395800441990840735235103168917393443116797179135103044166142312890625 : Int) * 769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841 := rfl
  have hBridge19 : (q11EdgeS002G000082F03LogP3 * (q11EdgeS002G000082F03LogY ^ 2)) = q11EdgeS002G000082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 3 q11EdgeS002G000082F03LogP3 q11EdgeS002G000082F03LogP4 q11EdgeS002G000082F03LogP3_exact hBridge19
theorem q11EdgeS002G000082F03LogP5_exact : (q11EdgeS002G000082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F03LogP5 := by
  have hBridge1 : q11EdgeS002G000082F03LogP5 = N3.frac (65677346456649209396137745772220898762167666614262676091656145842110716796680651674047095301571433006337890625) (4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449) := rfl
  have hBridge2 : q11EdgeS002G000082F03LogP4 = N3.frac (7143852486658133755395800441990840735235103168917393443116797179135103044166142312890625) (769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841) := rfl
  have hBridge3 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt4 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge8 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge10 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge9.trans hBridge8
  have hInt11 : (769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7143852486658133755395800441990840735235103168917393443116797179135103044166142312890625 : Int) * (9193547400272932444225 : Int) * (4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449 : Int) = (65677346456649209396137745772220898762167666614262676091656145842110716796680651674047095301571433006337890625 : Int) * 769342244441064736845693187169152551329511970368605320674461868110799374627474827950472719172419841 * 5266594666992289353242689 := rfl
  have hBridge15 : (q11EdgeS002G000082F03LogP4 * (q11EdgeS002G000082F03LogY ^ 2)) = N3.frac (65677346456649209396137745772220898762167666614262676091656145842110716796680651674047095301571433006337890625) (4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65677346456649209396137745772220898762167666614262676091656145842110716796680651674047095301571433006337890625 : Int) * 4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449 = (65677346456649209396137745772220898762167666614262676091656145842110716796680651674047095301571433006337890625 : Int) * 4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449 := rfl
  have hBridge19 : (q11EdgeS002G000082F03LogP4 * (q11EdgeS002G000082F03LogY ^ 2)) = q11EdgeS002G000082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 4 q11EdgeS002G000082F03LogP4 q11EdgeS002G000082F03LogP5 q11EdgeS002G000082F03LogP4_exact hBridge19
theorem q11EdgeS002G000082F03LogP6_exact : (q11EdgeS002G000082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F03LogP6 := by
  have hBridge1 : q11EdgeS002G000082F03LogP6 = N3.frac (603807797773352030454543154409964147268983679771406126907783163732642972931190082696626133115477775548111302570808765404511962890625) (21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361) := rfl
  have hBridge2 : q11EdgeS002G000082F03LogP5 = N3.frac (65677346456649209396137745772220898762167666614262676091656145842110716796680651674047095301571433006337890625) (4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449) := rfl
  have hBridge3 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hInt4 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge8 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge10 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge9.trans hBridge8
  have hInt11 : (4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65677346456649209396137745772220898762167666614262676091656145842110716796680651674047095301571433006337890625 : Int) * (9193547400272932444225 : Int) * (21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361 : Int) = (603807797773352030454543154409964147268983679771406126907783163732642972931190082696626133115477775548111302570808765404511962890625 : Int) * 4051813761665189812590924278934484180025229672144402022135766872753937230809195586005070737451710397995391559213488271792449 * 5266594666992289353242689 := rfl
  have hBridge15 : (q11EdgeS002G000082F03LogP5 * (q11EdgeS002G000082F03LogY ^ 2)) = N3.frac (603807797773352030454543154409964147268983679771406126907783163732642972931190082696626133115477775548111302570808765404511962890625) (21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (603807797773352030454543154409964147268983679771406126907783163732642972931190082696626133115477775548111302570808765404511962890625 : Int) * 21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361 = (603807797773352030454543154409964147268983679771406126907783163732642972931190082696626133115477775548111302570808765404511962890625 : Int) * 21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361 := rfl
  have hBridge19 : (q11EdgeS002G000082F03LogP5 * (q11EdgeS002G000082F03LogY ^ 2)) = q11EdgeS002G000082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03LogY ^ 2) 5 q11EdgeS002G000082F03LogP5 q11EdgeS002G000082F03LogP6 q11EdgeS002G000082F03LogP5_exact hBridge19
def q11EdgeS002G000082F03LogPositive : QI := ⟨((3902547362557 : Rat) / 1099511627776), ((3902547362559 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082F03LogPositive_exact : logPos q11EdgeS002G000082F03LogArgument q11EdgeS002G000082F03LogK = q11EdgeS002G000082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082F03LogArgument q11EdgeS002G000082F03LogK q11EdgeS002G000082F03LogDown q11EdgeS002G000082F03LogUp q11EdgeS002G000082F03LogY q11EdgeS002G000082F03LogH0 q11EdgeS002G000082F03LogP6 q11EdgeS002G000082F03LogPositive
    q11EdgeS002G000082F03LogDown_exact q11EdgeS002G000082F03LogUp_exact q11EdgeS002G000082F03LogY_exact q11EdgeS002G000082F03LogH0_exact q11EdgeS002G000082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F03LogDown = N3.frac (1195394615841) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082F03LogUp = N3.frac (597697307921) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G000082F03LogY = N3.frac (95882988065) (2294906243617) := rfl
  have hBridge7 : q11EdgeS002G000082F03LogH0 = N3.frac (2809542509637455894113691832524876573683301983089086188211489260563415606797814037843996055686458298366813017749577427002091132) (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157) := rfl
  have hBridge8 : q11EdgeS002G000082F03LogP6 = N3.frac (603807797773352030454543154409964147268983679771406126907783163732642972931190082696626133115477775548111302570808765404511962890625) (21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1195394615841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195394615840 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2294906243617 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294906243616 rfl
  have hInt15 : (0 : Int) * 2294906243617 ≤ (95882988065 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95882988065 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G000082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95882988065 : Int) * (2809542509637455894113691832524876573683301983089086188211489260563415606797814037843996055686458298366813017749577427002091132 : Int) * (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 : Int) = (269387330919678330972267017731070719330074137134321682816038568466477653802229536258685332139291756404425341572969365592034912739598339580 : Int) * 2294906243617 * 2807906936833976540125510525301597536757484162796070601340086442818478500950772541101514021054035305810806350534947372352167157 := rfl
  have hBridge21 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0) = N3.frac (269387330919678330972267017731070719330074137134321682816038568466477653802229536258685332139291756404425341572969365592034912739598339580) (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (269387330919678330972267017731070719330074137134321682816038568466477653802229536258685332139291756404425341572969365592034912739598339580 : Int) * (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 : Int) = (538774661839356661944534035462141438660148274268643365632077136932955307604459072517370664278583512808850683145938731184069825479196679160 : Int) * 1 * 6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) = N3.frac (538774661839356661944534035462141438660148274268643365632077136932955307604459072517370664278583512808850683145938731184069825479196679160) (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48971602726665404260084533771710287965447207077510562334990908604518265834202611418581231742226127870960863258045379395917747166962229355561056273925638201080737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95882988065 : Int) * (603807797773352030454543154409964147268983679771406126907783163732642972931190082696626133115477775548111302570808765404511962890625 : Int) * (48971602726665404260084533771710287965447207077510562334990908604518265834202611418581231742226127870960863258045379395917747166962229355561056273925638201080737 : Int) = (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625 : Int) * 2294906243617 * 21339260748831855601891479479209053302826027995456938177754557508885431120952465166549098421911144779016441470106818219528387210681013623688534655361 := rfl
  have hBridge31 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) = N3.frac (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625) (48971602726665404260084533771710287965447207077510562334990908604518265834202611418581231742226127870960863258045379395917747166962229355561056273925638201080737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2294906243617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (95882988065 : Int) * (95882988065 : Int) * (5266594666992289353242689 : Int) = (9193547400272932444225 : Int) * 2294906243617 * 2294906243617 := rfl
  have hBridge36 : (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) = N3.frac (9193547400272932444225) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G000082F03LogY ^ 2) = (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogY) := pow_two q11EdgeS002G000082F03LogY
  have hBridge38 : (q11EdgeS002G000082F03LogY ^ 2) = N3.frac (9193547400272932444225) (5266594666992289353242689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5266594666992289353242689 - (9193547400272932444225 : Int) * 1) * (5266594666992289353242689 : Int) = (5257401119592016420798464 : Int) * 1 * 5266594666992289353242689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2)) = N3.frac (5257401119592016420798464) (5266594666992289353242689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48971602726665404260084533771710287965447207077510562334990908604518265834202611418581231742226127870960863258045379395917747166962229355561056273925638201080737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5266594666992289353242689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48886116225538471657764378458602942682980742690435451469169162227777708121303478858825461502104932433043299976624683475753418973579885223317260998463791732621312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5257401119592016420798464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625 : Int) * 5266594666992289353242689 * (48886116225538471657764378458602942682980742690435451469169162227777708121303478858825461502104932433043299976624683475753418973579885223317260998463791732621312 : Int) = (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625 : Int) * 48971602726665404260084533771710287965447207077510562334990908604518265834202611418581231742226127870960863258045379395917747166962229355561056273925638201080737 * (5257401119592016420798464 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))) = N3.frac (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625) (48886116225538471657764378458602942682980742690435451469169162227777708121303478858825461502104932433043299976624683475753418973579885223317260998463791732621312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48886116225538471657764378458602942682980742690435451469169162227777708121303478858825461502104932433043299976624683475753418973579885223317260998463791732621312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625 : Int) * (24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656 : Int) = (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625 : Int) * 1 * 48886116225538471657764378458602942682980742690435451469169162227777708121303478858825461502104932433043299976624683475753418973579885223317260998463791732621312 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2)))) = N3.frac (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625) (24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G000082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G000082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G000082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G000082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((597697307921 : Int) * 1099511627776 - (1195394615841 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G000082F03LogUp - q11EdgeS002G000082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195394615841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1195394615841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1195394615841 : Int) = (1 : Int) * 1099511627776 * (1195394615841 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G000082F03LogUp - q11EdgeS002G000082F03LogDown) / q11EdgeS002G000082F03LogDown) = N3.frac (1) (1195394615841) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((538774661839356661944534035462141438660148274268643365632077136932955307604459072517370664278583512808850683145938731184069825479196679160 : Int) * 24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656 - (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625 : Int) * 6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869) * (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) = (472092418393673946570668499896057341751004268688591468253935543889704374695661535741435994047249938070740923002347734219415583289105174140541863124227782622900665 : Int) * 6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 * 24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) = N3.frac (472092418393673946570668499896057341751004268688591468253935543889704374695661535741435994047249938070740923002347734219415583289105174140541863124227782622900665) (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G000082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((472092418393673946570668499896057341751004268688591468253935543889704374695661535741435994047249938070740923002347734219415583289105174140541863124227782622900665 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536) * (538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 : Int) = (1911243242251162146513474187689574675315058248160392804664840317043120351020855226453423257498707319064496274440245868085232474732396159572862799669128187206327401348514241112681 : Int) * 5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) + ((q11EdgeS002G000082F03LogK : Rat) * L2.lo)) = N3.frac (1911243242251162146513474187689574675315058248160392804664840317043120351020855226453423257498707319064496274440245868085232474732396159572862799669128187206327401348514241112681) (538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((538774661839356661944534035462141438660148274268643365632077136932955307604459072517370664278583512808850683145938731184069825479196679160 : Int) * 24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656 + (57894895867456246311116477799318044449669864512201515594566848443784947024467416765446966537278456819652304857688460670678205434991519775390625 : Int) * 6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869) * (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) = (472092418393673973318110390660843137486817011973528004001412948526804579385545516770081519351196483707239463224994784898780427541174003993872774090309918853369415 : Int) * 6443883160835777996476137633334285639089258062353698487329304104810622162812210575333465281528573214637973454391964632767496531920148286869 * 24443058112769235828882189229301471341490371345217725734584581113888854060651739429412730751052466216521649988312341737876709486789942611658630499231895866310656 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) = N3.frac (472092418393673973318110390660843137486817011973528004001412948526804579385545516770081519351196483707239463224994784898780427541174003993872774090309918853369415) (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195394615841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((472092418393673973318110390660843137486817011973528004001412948526804579385545516770081519351196483707239463224994784898780427541174003993872774090309918853369415 : Int) * 1195394615841 + (1 : Int) * 5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536) * (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) = (472092418398397389627022992179193032207596207067784784392276046346576147430362613894380822913525670297706305652115712381034018694313212113576745414141006851018311 : Int) * 5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 * 1195394615841 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) + ((q11EdgeS002G000082F03LogUp - q11EdgeS002G000082F03LogDown) / q11EdgeS002G000082F03LogDown)) = N3.frac (472092418398397389627022992179193032207596207067784784392276046346576147430362613894380822913525670297706305652115712381034018694313212113576745414141006851018311) (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G000082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((472092418398397389627022992179193032207596207067784784392276046346576147430362613894380822913525670297706305652115712381034018694313212113576745414141006851018311 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536) * (538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 : Int) = (1911243242251612609148951847334977980162675480191169449899688518924586095607623020999501601396176695749442056783846482312689610995452799499800139618464773962517068499642327176599 : Int) * 5646346424049693476471785711968639879884275780745294644689038237308325288010551808194340803493119696016501147300150941449519891448476743293143645322567945117761536 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) + ((q11EdgeS002G000082F03LogUp - q11EdgeS002G000082F03LogDown) / q11EdgeS002G000082F03LogDown)) + ((q11EdgeS002G000082F03LogK : Rat) * L2.hi)) = N3.frac (1911243242251612609148951847334977980162675480191169449899688518924586095607623020999501601396176695749442056783846482312689610995452799499800139618464773962517068499642327176599) (538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902547362557 : Int) * 538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 ≤ (1911243242251162146513474187689574675315058248160392804664840317043120351020855226453423257498707319064496274440245868085232474732396159572862799669128187206327401348514241112681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48094268618232180485029873211360078289116671611395536952280729342033771994238638416081213279881533303142251738247308271627490557621074193949920503278858581750724921227745427456 rfl
  have hInt114 : (1911243242251162146513474187689574675315058248160392804664840317043120351020855226453423257498707319064496274440245868085232474732396159572862799669128187206327401348514241112681 : Int) * 1099511627776 < ((3902547362557 : Int)+1) * 538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490383287996614380610378157486332781349505209944666650689725022964744686411308676055577570012232695519232201548891720415803834539317702136344082537279760451849275078772254572543 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) + ((q11EdgeS002G000082F03LogK : Rat) * L2.lo))) = N3.frac (3902547362557) 1099511627776 := root129_rdn_cert (3902547362557 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902547362559 : Int)-1) * 538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 < (1911243242251612609148951847334977980162675480191169449899688518924586095607623020999501601396176695749442056783846482312689610995452799499800139618464773962517068499642327176599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4905617589694103389916511527241643797210121707753600267341612416173565480826259873292835964607163398879284515928885445040064812670655914199793072664812276629227731128705613823 rfl
  have hInt118 : (1911243242251612609148951847334977980162675480191169449899688518924586095607623020999501601396176695749442056783846482312689610995452799499800139618464773962517068499642327176599 : Int) * 1099511627776 ≤ (3902547362559 : Int) * 538477556614846561095408030697692859638621881556062187642005752306778458405547314471658783292114228822374453287139028687431325096938776330294003040558619033600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 533571939025152457705491519170451215841411759848308587374664139890604892924721054598365947327507065423495168771210143242391260284268120416094209967893806756970772268871294386176 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) + ((q11EdgeS002G000082F03LogUp - q11EdgeS002G000082F03LogDown) / q11EdgeS002G000082F03LogDown)) + ((q11EdgeS002G000082F03LogK : Rat) * L2.hi))) = N3.frac (3902547362559) 1099511627776 := root129_rup_cert (3902547362559 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G000082F03LogPositive.lo = N3.frac (3902547362557) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G000082F03LogPositive.hi = N3.frac (3902547362559) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902547362557 : Int) * 1099511627776 = (3902547362557 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) + ((q11EdgeS002G000082F03LogK : Rat) * L2.lo))) = q11EdgeS002G000082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902547362559 : Int) * 1099511627776 = (3902547362559 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G000082F03LogY * q11EdgeS002G000082F03LogP6) / ((1 : Rat) - (q11EdgeS002G000082F03LogY ^ 2))))) + ((q11EdgeS002G000082F03LogUp - q11EdgeS002G000082F03LogDown) / q11EdgeS002G000082F03LogDown)) + ((q11EdgeS002G000082F03LogK : Rat) * L2.hi))) = q11EdgeS002G000082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G000082F03LogValue : QI := ⟨((3902547362557 : Rat) / 1099511627776), ((3902547362559 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082F03LogValue_exact : logI q11EdgeS002G000082F03LogArgument = q11EdgeS002G000082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082F03LogArgument q11EdgeS002G000082F03LogK q11EdgeS002G000082F03LogPositive q11EdgeS002G000082F03LogValue q11EdgeS002G000082F03LogK_exact q11EdgeS002G000082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F03LogArgument = N3.frac (213970951348115194719536649648981164750761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (213970951348115194719536649648981164750761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213970951348115194719536649648981164750760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F03LogPositive.lo = N3.frac (3902547362557) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082F03LogPositive.hi = N3.frac (3902547362559) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082F03LogValue.lo = N3.frac (3902547362557) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082F03LogValue.hi = N3.frac (3902547362559) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902547362557 : Int) * 1099511627776 = (3902547362557 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082F03LogPositive.lo = q11EdgeS002G000082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902547362559 : Int) * 1099511627776 = (3902547362559 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082F03LogPositive.hi = q11EdgeS002G000082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082F03AtanMagnitude : Rat := ((462437696271870839181 : Rat) / 11060217668750000000)
def q11EdgeS002G000082F03AtanReduced : Rat := ((11060217668750000000 : Rat) / 462437696271870839181)
def q11EdgeS002G000082F03AtanRatio : Rat := ((11060217668750000000 : Rat) / 462437696271870839181)
def q11EdgeS002G000082F03AtanDown : Rat := ((26297246159 : Rat) / 1099511627776)
def q11EdgeS002G000082F03AtanUp : Rat := ((1643577885 : Rat) / 68719476736)
def q11EdgeS002G000082F03AtanIndex : Nat := 0
theorem q11EdgeS002G000082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082F03AtanArgument = q11EdgeS002G000082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082F03AtanArgument = N3.frac (462437696271870839181) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (462437696271870839181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462437696271870839181 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082F03AtanMagnitude = N3.frac (462437696271870839181) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462437696271870839181 : Int) * 11060217668750000000 = (462437696271870839181 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082F03AtanArgument = q11EdgeS002G000082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082F03AtanMagnitude = q11EdgeS002G000082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G000082F03AtanMagnitude = N3.frac (462437696271870839181) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (462437696271870839181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451377478603120839180 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (462437696271870839181 : Int) = (11060217668750000000 : Int) * 1 * (462437696271870839181 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082F03AtanMagnitude) = N3.frac (11060217668750000000) (462437696271870839181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082F03AtanReduced = N3.frac (11060217668750000000) (462437696271870839181) := rfl
  have hInt14 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 462437696271870839181 = (11060217668750000000 : Int) * 462437696271870839181 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082F03AtanMagnitude) = q11EdgeS002G000082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082F03AtanIndex_exact : atIdx q11EdgeS002G000082F03AtanReduced = q11EdgeS002G000082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G000082F03AtanReduced = N3.frac (11060217668750000000) (462437696271870839181) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (462437696271870839181 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462437696271870839180 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 462437696271870839181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373955954921870839180 rfl
  have hBridge13 : q11EdgeS002G000082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082F03AtanIndex]
theorem q11EdgeS002G000082F03AtanRatio_exact : (q11EdgeS002G000082F03AtanReduced - (q11EdgeS002G000082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082F03AtanReduced * ((q11EdgeS002G000082F03AtanIndex : Rat) / 4)) = q11EdgeS002G000082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G000082F03AtanReduced = N3.frac (11060217668750000000) (462437696271870839181) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 462437696271870839181) * (462437696271870839181 : Int) = (11060217668750000000 : Int) * 462437696271870839181 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082F03AtanReduced - ((q11EdgeS002G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (462437696271870839181) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 462437696271870839181 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082F03AtanReduced * ((q11EdgeS002G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082F03AtanReduced * ((q11EdgeS002G000082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (462437696271870839181 : Int) = (11060217668750000000 : Int) * 462437696271870839181 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F03AtanReduced - ((q11EdgeS002G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F03AtanReduced * ((q11EdgeS002G000082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (462437696271870839181) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082F03AtanRatio = N3.frac (11060217668750000000) (462437696271870839181) := rfl
  have hInt35 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (462437696271870839181 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 462437696271870839181 = (11060217668750000000 : Int) * 462437696271870839181 := rfl
  have hBridge38 : ((q11EdgeS002G000082F03AtanReduced - ((q11EdgeS002G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082F03AtanReduced * ((q11EdgeS002G000082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082F03AtanDown_exact : rdn q11EdgeS002G000082F03AtanRatio = q11EdgeS002G000082F03AtanDown := by
  have hBridge1 : q11EdgeS002G000082F03AtanRatio = N3.frac (11060217668750000000) (462437696271870839181) := rfl
  have hInt2 : 0 < (462437696271870839181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26297246159 : Int) * 462437696271870839181 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461924421803341044221 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((26297246159 : Int)+1) * 462437696271870839181 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513274468529794959 rfl
  have hBridge5 : (rdn q11EdgeS002G000082F03AtanRatio) = N3.frac (26297246159) 1099511627776 := root129_rdn_cert (26297246159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26297246159 : Int) * 1099511627776 = (26297246159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082F03AtanRatio) = q11EdgeS002G000082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082F03AtanUp_exact : rup q11EdgeS002G000082F03AtanRatio = q11EdgeS002G000082F03AtanUp := by
  have hBridge1 : q11EdgeS002G000082F03AtanRatio = N3.frac (11060217668750000000) (462437696271870839181) := rfl
  have hInt2 : 0 < (462437696271870839181 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26297246160 : Int)-1) * 462437696271870839181 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461924421803341044220 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (26297246160 : Int) * 462437696271870839181 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 513274468529794960 rfl
  have hBridge5 : (rup q11EdgeS002G000082F03AtanRatio) = N3.frac (26297246160) 1099511627776 := root129_rup_cert (26297246160 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082F03AtanUp = N3.frac (1643577885) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26297246160 : Int) * 68719476736 = (1643577885 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082F03AtanRatio) = q11EdgeS002G000082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082F03AtanH0 : Rat := ((8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G000082F03AtanH1 : Rat := ((2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G000082F03AtanH2 : Rat := ((1223924944658426256102113240187008035398552749004039761305383796329189147493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G000082F03AtanH3 : Rat := ((144624318161409917165533400693987354823726879261055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G000082F03AtanH4 : Rat := ((13291960109360997559488407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G000082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082F03AtanP1 : Rat := ((691545155547040253281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G000082F03AtanP2 : Rat := ((478234702160580098792149845819740631264961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G000082F03AtanP3 : Rat := ((330720891493630831906819913087784290739661314810866092860587041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G000082F03AtanP4 : Rat := ((228708430350618755411774651037995817392920073791701456357812722708766755730986331521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G000082F03AtanP5 : Rat := ((158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G000082F03AtanP6 : Rat := ((109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G000082F03AtanH6_exact : hsum (-q11EdgeS002G000082F03AtanDown ^ 2) 6 0 = q11EdgeS002G000082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge8 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (-691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082F03AtanH5_exact : hsum (-q11EdgeS002G000082F03AtanDown ^ 2) 5 1 = q11EdgeS002G000082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge8 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (-691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-691545155547040253281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH6)) = q11EdgeS002G000082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F03AtanDown ^ 2) 5 0 q11EdgeS002G000082F03AtanH6 q11EdgeS002G000082F03AtanH5 q11EdgeS002G000082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_41265232a6e6bffb : q11EdgeS002G000082F03AtanH4 = N3.frac (13291960109360997559488407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanH4_exact : hsum (-q11EdgeS002G000082F03AtanDown ^ 2) 4 2 = q11EdgeS002G000082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge8 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (-691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F03AtanH4 = N3.frac (13291960109360997559488407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41265232a6e6bffb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-691545155547040253281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-691545155547040253281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH5) = N3.frac (-691545155547040253281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-691545155547040253281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291960109360997559488407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH5)) = N3.frac (13291960109360997559488407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291960109360997559488407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291960109360997559488407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH5)) = q11EdgeS002G000082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F03AtanDown ^ 2) 4 1 q11EdgeS002G000082F03AtanH5 q11EdgeS002G000082F03AtanH4 q11EdgeS002G000082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_588098601018b0d9 : q11EdgeS002G000082F03AtanH3 = N3.frac (144624318161409917165533400693987354823726879261055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanH3_exact : hsum (-q11EdgeS002G000082F03AtanDown ^ 2) 3 3 = q11EdgeS002G000082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge8 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (-691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F03AtanH3 = N3.frac (144624318161409917165533400693987354823726879261055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_588098601018b0d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F03AtanH4 = N3.frac (13291960109360997559488407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_41265232a6e6bffb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-691545155547040253281 : Int) * (13291960109360997559488407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9191990621353105233056820703523446030063213367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH4) = N3.frac (-9191990621353105233056820703523446030063213367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9191990621353105233056820703523446030063213367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144624318161409917165533400693987354823726879261055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH4)) = N3.frac (144624318161409917165533400693987354823726879261055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144624318161409917165533400693987354823726879261055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144624318161409917165533400693987354823726879261055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH4)) = q11EdgeS002G000082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F03AtanDown ^ 2) 3 2 q11EdgeS002G000082F03AtanH4 q11EdgeS002G000082F03AtanH3 q11EdgeS002G000082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1427fbda4be38ad8 : q11EdgeS002G000082F03AtanH2 = N3.frac (1223924944658426256102113240187008035398552749004039761305383796329189147493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanH2_exact : hsum (-q11EdgeS002G000082F03AtanDown ^ 2) 2 4 = q11EdgeS002G000082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge8 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (-691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F03AtanH2 = N3.frac (1223924944658426256102113240187008035398552749004039761305383796329189147493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1427fbda4be38ad8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F03AtanH3 = N3.frac (144624318161409917165533400693987354823726879261055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_588098601018b0d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-691545155547040253281 : Int) * (144624318161409917165533400693987354823726879261055 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-100014246598816859822385565566899213978718306152835334577860233319271455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH3) = N3.frac (-100014246598816859822385565566899213978718306152835334577860233319271455) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-100014246598816859822385565566899213978718306152835334577860233319271455 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223924944658426256102113240187008035398552749004039761305383796329189147493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH3)) = N3.frac (1223924944658426256102113240187008035398552749004039761305383796329189147493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223924944658426256102113240187008035398552749004039761305383796329189147493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223924944658426256102113240187008035398552749004039761305383796329189147493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH3)) = q11EdgeS002G000082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F03AtanDown ^ 2) 2 3 q11EdgeS002G000082F03AtanH3 q11EdgeS002G000082F03AtanH2 q11EdgeS002G000082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e2cc8831e391ae54 : q11EdgeS002G000082F03AtanH1 = N3.frac (2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanH1_exact : hsum (-q11EdgeS002G000082F03AtanDown ^ 2) 1 5 = q11EdgeS002G000082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge8 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (-691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F03AtanH1 = N3.frac (2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2cc8831e391ae54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F03AtanH2 = N3.frac (1223924944658426256102113240187008035398552749004039761305383796329189147493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1427fbda4be38ad8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-691545155547040253281 : Int) * (1223924944658426256102113240187008035398552749004039761305383796329189147493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-846399366231714019055085003681637299537182111075681281954103371283649475160197495712927186174533 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH2) = N3.frac (-846399366231714019055085003681637299537182111075681281954103371283649475160197495712927186174533) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-846399366231714019055085003681637299537182111075681281954103371283649475160197495712927186174533 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH2)) = N3.frac (2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH2)) = q11EdgeS002G000082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F03AtanDown ^ 2) 1 4 q11EdgeS002G000082F03AtanH2 q11EdgeS002G000082F03AtanH1 q11EdgeS002G000082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b693c94a3b2ca810 : q11EdgeS002G000082F03AtanH0 = N3.frac (8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanH0_exact : hsum (-q11EdgeS002G000082F03AtanDown ^ 2) 0 6 = q11EdgeS002G000082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge8 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (-691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082F03AtanH0 = N3.frac (8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b693c94a3b2ca810
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082F03AtanH1 = N3.frac (2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2cc8831e391ae54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-691545155547040253281 : Int) * (2466218627122419431147194985622151055066586541210858268006878953663380133801479637780808283225570747 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1705501544106381611915067205955570708136870791490243748455942298435256074315988706547818010672688722214199790094664370907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH1) = N3.frac (-1705501544106381611915067205955570708136870791490243748455942298435256074315988706547818010672688722214199790094664370907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1705501544106381611915067205955570708136870791490243748455942298435256074315988706547818010672688722214199790094664370907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH1)) = N3.frac (8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082F03AtanDown ^ 2)) * q11EdgeS002G000082F03AtanH1)) = q11EdgeS002G000082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082F03AtanDown ^ 2) 0 5 q11EdgeS002G000082F03AtanH1 q11EdgeS002G000082F03AtanH0 q11EdgeS002G000082F03AtanH1_exact hBridge33
theorem q11EdgeS002G000082F03AtanP0_exact : (q11EdgeS002G000082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_33c57bffa9f162cd : q11EdgeS002G000082F03AtanP1 = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanP1_exact : (q11EdgeS002G000082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G000082F03AtanP1 = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33c57bffa9f162cd
  have hBridge2 : q11EdgeS002G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge10 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (691545155547040253281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F03AtanP0 * (q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (691545155547040253281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (691545155547040253281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F03AtanP0 * (q11EdgeS002G000082F03AtanDown ^ 2)) = q11EdgeS002G000082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03AtanDown ^ 2) 0 q11EdgeS002G000082F03AtanP0 q11EdgeS002G000082F03AtanP1 q11EdgeS002G000082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0806618ab4012ad0 : q11EdgeS002G000082F03AtanP2 = N3.frac (478234702160580098792149845819740631264961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanP2_exact : (q11EdgeS002G000082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G000082F03AtanP2 = N3.frac (478234702160580098792149845819740631264961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0806618ab4012ad0
  have hBridge2 : q11EdgeS002G000082F03AtanP1 = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33c57bffa9f162cd
  have hBridge3 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge10 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (691545155547040253281 : Int) * (691545155547040253281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (478234702160580098792149845819740631264961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F03AtanP1 * (q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (478234702160580098792149845819740631264961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478234702160580098792149845819740631264961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (478234702160580098792149845819740631264961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F03AtanP1 * (q11EdgeS002G000082F03AtanDown ^ 2)) = q11EdgeS002G000082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03AtanDown ^ 2) 1 q11EdgeS002G000082F03AtanP1 q11EdgeS002G000082F03AtanP2 q11EdgeS002G000082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f6df31ee1df7df8e : q11EdgeS002G000082F03AtanP3 = N3.frac (330720891493630831906819913087784290739661314810866092860587041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanP3_exact : (q11EdgeS002G000082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G000082F03AtanP3 = N3.frac (330720891493630831906819913087784290739661314810866092860587041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6df31ee1df7df8e
  have hBridge2 : q11EdgeS002G000082F03AtanP2 = N3.frac (478234702160580098792149845819740631264961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0806618ab4012ad0
  have hBridge3 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge10 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478234702160580098792149845819740631264961 : Int) * (691545155547040253281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (330720891493630831906819913087784290739661314810866092860587041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F03AtanP2 * (q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (330720891493630831906819913087784290739661314810866092860587041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (330720891493630831906819913087784290739661314810866092860587041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (330720891493630831906819913087784290739661314810866092860587041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F03AtanP2 * (q11EdgeS002G000082F03AtanDown ^ 2)) = q11EdgeS002G000082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03AtanDown ^ 2) 2 q11EdgeS002G000082F03AtanP2 q11EdgeS002G000082F03AtanP3 q11EdgeS002G000082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_51dac141352a709c : q11EdgeS002G000082F03AtanP4 = N3.frac (228708430350618755411774651037995817392920073791701456357812722708766755730986331521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanP4_exact : (q11EdgeS002G000082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G000082F03AtanP4 = N3.frac (228708430350618755411774651037995817392920073791701456357812722708766755730986331521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51dac141352a709c
  have hBridge2 : q11EdgeS002G000082F03AtanP3 = N3.frac (330720891493630831906819913087784290739661314810866092860587041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f6df31ee1df7df8e
  have hBridge3 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge10 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (330720891493630831906819913087784290739661314810866092860587041 : Int) * (691545155547040253281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (228708430350618755411774651037995817392920073791701456357812722708766755730986331521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F03AtanP3 * (q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (228708430350618755411774651037995817392920073791701456357812722708766755730986331521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (228708430350618755411774651037995817392920073791701456357812722708766755730986331521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (228708430350618755411774651037995817392920073791701456357812722708766755730986331521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F03AtanP3 * (q11EdgeS002G000082F03AtanDown ^ 2)) = q11EdgeS002G000082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03AtanDown ^ 2) 3 q11EdgeS002G000082F03AtanP3 q11EdgeS002G000082F03AtanP4 q11EdgeS002G000082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0957bbccb8ca9b64 : q11EdgeS002G000082F03AtanP5 = N3.frac (158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanP5_exact : (q11EdgeS002G000082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G000082F03AtanP5 = N3.frac (158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0957bbccb8ca9b64
  have hBridge2 : q11EdgeS002G000082F03AtanP4 = N3.frac (228708430350618755411774651037995817392920073791701456357812722708766755730986331521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51dac141352a709c
  have hBridge3 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge10 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (228708430350618755411774651037995817392920073791701456357812722708766755730986331521 : Int) * (691545155547040253281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F03AtanP4 * (q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F03AtanP4 * (q11EdgeS002G000082F03AtanDown ^ 2)) = q11EdgeS002G000082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03AtanDown ^ 2) 4 q11EdgeS002G000082F03AtanP4 q11EdgeS002G000082F03AtanP5 q11EdgeS002G000082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4a575195f9dc44b9 : q11EdgeS002G000082F03AtanP6 = N3.frac (109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanP6_exact : (q11EdgeS002G000082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G000082F03AtanP6 = N3.frac (109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a575195f9dc44b9
  have hBridge2 : q11EdgeS002G000082F03AtanP5 = N3.frac (158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0957bbccb8ca9b64
  have hBridge3 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26297246159 : Int) * (26297246159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (691545155547040253281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082F03AtanDown ^ 2) = (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanDown) := pow_two q11EdgeS002G000082F03AtanDown
  have hBridge10 : (q11EdgeS002G000082F03AtanDown ^ 2) = N3.frac (691545155547040253281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158162207041738069223645221472667922981859229834135243613890909508520565544600067388802751850196873970401 : Int) * (691545155547040253281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082F03AtanP5 * (q11EdgeS002G000082F03AtanDown ^ 2)) = N3.frac (109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082F03AtanP5 * (q11EdgeS002G000082F03AtanDown ^ 2)) = q11EdgeS002G000082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082F03AtanDown ^ 2) 5 q11EdgeS002G000082F03AtanP5 q11EdgeS002G000082F03AtanP6 q11EdgeS002G000082F03AtanP5_exact hBridge19
def q11EdgeS002G000082F03AtanSeries : QI := ⟨((3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Rat) / (45045 * 2 ^ 520)), ((3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G000082F03AtanShifted : QI := ⟨((3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Rat) / (45045 * 2 ^ 520)), ((3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G000082F03AtanPositive : QI := ⟨((4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G000082F03AtanValue : QI := ⟨((1700816592593 : Rat) / 1099511627776), ((1700816592595 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_56457d0639f965a8 : q11EdgeS002G000082F03AtanSeries.lo = N3.frac (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61b22750b416ca93 : q11EdgeS002G000082F03AtanSeries.hi = N3.frac (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanSeries_exact : atser q11EdgeS002G000082F03AtanRatio = q11EdgeS002G000082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082F03AtanRatio q11EdgeS002G000082F03AtanDown q11EdgeS002G000082F03AtanUp q11EdgeS002G000082F03AtanH0 q11EdgeS002G000082F03AtanP6 q11EdgeS002G000082F03AtanSeries
    q11EdgeS002G000082F03AtanDown_exact q11EdgeS002G000082F03AtanUp_exact q11EdgeS002G000082F03AtanH0_exact q11EdgeS002G000082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F03AtanDown = N3.frac (26297246159) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082F03AtanUp = N3.frac (1643577885) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G000082F03AtanH0 = N3.frac (8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b693c94a3b2ca810
  have hBridge7 : q11EdgeS002G000082F03AtanP6 = N3.frac (109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4a575195f9dc44b9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26297246159 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26297246159 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26297246159 : Int) * (8945790326027031881545844863784480573844293701361769228209778728114908754214038750685173331105004897203190291095475400176933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (235249650290333721877152011826566309974336968402203678905983998104159689547390605600332832999650325258652785725056582369581839254650347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanH0) = N3.frac (235249650290333721877152011826566309974336968402203678905983998104159689547390605600332832999650325258652785725056582369581839254650347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26297246159 : Int) * (109376308070341938350260819474888260050511503690628155192683884455312349227672654418515426858891259665857914263637599137135681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2876295697288400240098011131584197693567506786413685578438062185393662482872681327916639187447223613246653659309195167277023001439099279 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanP6) = N3.frac (2876295697288400240098011131584197693567506786413685578438062185393662482872681327916639187447223613246653659309195167277023001439099279) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2876295697288400240098011131584197693567506786413685578438062185393662482872681327916639187447223613246653659309195167277023001439099279 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2876295697288400240098011131584197693567506786413685578438062185393662482872681327916639187447223613246653659309195167277023001439099279 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanP6) / (13 : Rat)) = N3.frac (2876295697288400240098011131584197693567506786413685578438062185393662482872681327916639187447223613246653659309195167277023001439099279) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((235249650290333721877152011826566309974336968402203678905983998104159689547390605600332832999650325258652785725056582369581839254650347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2876295697288400240098011131584197693567506786413685578438062185393662482872681327916639187447223613246653659309195167277023001439099279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanH0) - ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanP6) / (13 : Rat))) = N3.frac (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((235249650290333721877152011826566309974336968402203678905983998104159689547390605600332832999650325258652785725056582369581839254650347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2876295697288400240098011131584197693567506786413685578438062185393662482872681327916639187447223613246653659309195167277023001439099279 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3697191891786855551859707462461828915460236018141980669838120976105307316808694032265696210107192161538346415361282779159223372323750999300342857287885917761671 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanH0) + ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanP6) / (13 : Rat))) = N3.frac (3697191891786855551859707462461828915460236018141980669838120976105307316808694032265696210107192161538346415361282779159223372323750999300342857287885917761671) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1643577885 : Int) * 1099511627776 - (26297246159 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G000082F03AtanUp - q11EdgeS002G000082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3697191891786855551859707462461828915460236018141980669838120976105307316808694032265696210107192161538346415361282779159223372323750999300342857287885917761671 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanH0) + ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F03AtanUp - q11EdgeS002G000082F03AtanDown)) = N3.frac (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082F03AtanSeries.lo = N3.frac (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56457d0639f965a8
  have hBridge52 : q11EdgeS002G000082F03AtanSeries.hi = N3.frac (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61b22750b416ca93
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanH0) - ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanP6) / (13 : Rat))) = q11EdgeS002G000082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanH0) + ((q11EdgeS002G000082F03AtanDown * q11EdgeS002G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G000082F03AtanUp - q11EdgeS002G000082F03AtanDown)) = q11EdgeS002G000082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3a94f03de0e2d7f3 : q11EdgeS002G000082F03AtanShifted.lo = N3.frac (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed7258583ac0c69f : q11EdgeS002G000082F03AtanShifted.hi = N3.frac (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanShifted_exact : atanS q11EdgeS002G000082F03AtanReduced = q11EdgeS002G000082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082F03AtanReduced q11EdgeS002G000082F03AtanRatio q11EdgeS002G000082F03AtanIndex q11EdgeS002G000082F03AtanSeries q11EdgeS002G000082F03AtanShifted
    q11EdgeS002G000082F03AtanIndex_exact q11EdgeS002G000082F03AtanRatio_exact q11EdgeS002G000082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F03AtanSeries.lo = N3.frac (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56457d0639f965a8
  have hBridge5 : q11EdgeS002G000082F03AtanSeries.hi = N3.frac (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61b22750b416ca93
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082F03AtanSeries.lo) = N3.frac (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082F03AtanSeries.hi) = N3.frac (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082F03AtanShifted.lo = N3.frac (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a94f03de0e2d7f3
  have hBridge17 : q11EdgeS002G000082F03AtanShifted.hi = N3.frac (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed7258583ac0c69f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082F03AtanSeries.lo) = q11EdgeS002G000082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082F03AtanSeries.hi) = q11EdgeS002G000082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_89442961f90a861b : q11EdgeS002G000082F03AtanPositive.lo = N3.frac (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c475b753227ff5cb : q11EdgeS002G000082F03AtanPositive.hi = N3.frac (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082F03AtanPositive_exact : atanP q11EdgeS002G000082F03AtanMagnitude = q11EdgeS002G000082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082F03AtanMagnitude q11EdgeS002G000082F03AtanReduced q11EdgeS002G000082F03AtanShifted q11EdgeS002G000082F03AtanPositive
    q11EdgeS002G000082F03AtanReduced_exact q11EdgeS002G000082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F03AtanMagnitude = N3.frac (462437696271870839181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (462437696271870839181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451377478603120839180 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082F03AtanShifted.lo = N3.frac (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a94f03de0e2d7f3
  have hBridge24 : q11EdgeS002G000082F03AtanShifted.hi = N3.frac (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed7258583ac0c69f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3697191891927474715308691332524412962676269194384426273174464601595758042055018902240832552465511349950841411202177183271587133652076453364816398099507758739591 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F03AtanShifted.hi) = N3.frac (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3697191891786855551839774733279620301796356801000102179821698154075460475750118261320918129100884479935884105792273519519424062464738276791113087887912959758201 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F03AtanShifted.lo) = N3.frac (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082F03AtanPositive.lo = N3.frac (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89442961f90a861b
  have hBridge46 : q11EdgeS002G000082F03AtanPositive.hi = N3.frac (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c475b753227ff5cb
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082F03AtanShifted.hi) = q11EdgeS002G000082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082F03AtanShifted.lo) = q11EdgeS002G000082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082F03AtanValue_exact : atanI q11EdgeS002G000082F03AtanArgument = q11EdgeS002G000082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082F03AtanArgument q11EdgeS002G000082F03AtanMagnitude q11EdgeS002G000082F03AtanPositive q11EdgeS002G000082F03AtanValue
    q11EdgeS002G000082F03AtanMagnitude_exact q11EdgeS002G000082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F03AtanArgument = N3.frac (462437696271870839181) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (462437696271870839181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462437696271870839181 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082F03AtanPositive.lo = N3.frac (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_89442961f90a861b
  have hBridge10 : q11EdgeS002G000082F03AtanPositive.hi = N3.frac (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c475b753227ff5cb
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700816592593 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2424096005810098591990923632820457936390703272027526736956580148461528324796002017144244493360673657693072462358839781690625139519893722143241365950823020480112748749737951232 rfl
  have hInt13 : (4561756256688966094458096774803189612599489216396911849030741268313119964763808408710792223924409092803460979152165811156681403439463881747649689673671220359085034025774905557 : Int) * 1099511627776 < ((1700816592593 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 524901592843535618703958965051526139841269547252670331888917045056278612384969289350093532815733397484161351371679086281578686902294428458502304554445817919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G000082F03AtanPositive.lo) = N3.frac (1700816592593) 1099511627776 := root129_rdn_cert (1700816592593 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700816592595 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2424096022440403970706057703540830782563155089599578813124740551700154058143852344237419853722039048509722623905538797944063527542649323267741512539065280185878453218101428223 rfl
  have hInt17 : (4561756256691648192164738518000559206170356977953935421705159159438945571047384127728153796287404153002904968962039234062117801984803681909000106049503070211317652219609843499 : Int) * 1099511627776 ≤ (1700816592595 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 524901576213230239988824894331153293668817729680618255720756641817652879037118962256918172454368006667511189824980070028140298879538827334002157966203558214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G000082F03AtanPositive.hi) = N3.frac (1700816592595) 1099511627776 := root129_rup_cert (1700816592595 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082F03AtanValue.lo = N3.frac (1700816592593) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082F03AtanValue.hi = N3.frac (1700816592595) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700816592593 : Int) * 1099511627776 = (1700816592593 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082F03AtanPositive.lo) = q11EdgeS002G000082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700816592595 : Int) * 1099511627776 = (1700816592595 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082F03AtanPositive.hi) = q11EdgeS002G000082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082F03 : EV := ⟨⟨((1315606425767 : Rat) / 274877906944), ((1315606425769 : Rat) / 274877906944)⟩, ⟨((3902547362557 : Rat) / 2199023255552), ((3902547362559 : Rat) / 2199023255552)⟩, ⟨((1700816592593 : Rat) / 1099511627776), ((1700816592595 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G000082F03AtU_exact : edge q11EdgeS002G000082F03U q11EdgeS002G000082Y = q11EdgeS002G000082F03 := by
  refine q11Edge082_exact q11EdgeS002G000082F03U q11EdgeS002G000082Y q11EdgeS002G000082F03LogArgument q11EdgeS002G000082F03AtanArgument q11EdgeS002G000082F03LogValue q11EdgeS002G000082F03AtanValue q11EdgeS002G000082F03
    q11EdgeS002G000082F03LogArgument_exact q11EdgeS002G000082F03AtanArgument_exact q11EdgeS002G000082F03LogValue_exact q11EdgeS002G000082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082F03U = N3.frac (462437696271870839181) (78423583877207845000) := rfl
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
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (462437696271870839181 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462437696271870839181 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082F03LogValue.lo = N3.frac (3902547362557) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082F03LogValue.hi = N3.frac (3902547362559) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902547362557 : Int) * (2199023255552 : Int) = (3902547362557 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.lo) = N3.frac (3902547362557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902547362559 : Int) * (2199023255552 : Int) = (3902547362559 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.hi) = N3.frac (3902547362559) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082F03AtanValue.lo = N3.frac (1700816592593) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082F03AtanValue.hi = N3.frac (1700816592595) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902547362557 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703524107005 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.lo) - (1 : Rat)) = N3.frac (1703524107005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (34491056945942586784730841088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (462437696271870839181 : Int) * (1703524107005 : Int) * (34491056945942586784730841088000 : Int) = (157554752717397637803302598112581 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.lo) - (1 : Rat))) = N3.frac (157554752717397637803302598112581) (34491056945942586784730841088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1700816592593 : Int) * (1077845529560705837022838784 : Int) = (235142521608753362219609375 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082F03AtanValue.lo) = N3.frac (235142521608753362219609375) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (34491056945942586784730841088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (34491056945942586784730841088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((157554752717397637803302598112581 : Int) * 1077845529560705837022838784 + (235142521608753362219609375 : Int) * 34491056945942586784730841088000) * (34491056945942586784730841088000 : Int) = (165079313408877745394330098112581 : Int) * 34491056945942586784730841088000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F03AtanValue.lo)) = N3.frac (165079313408877745394330098112581) (34491056945942586784730841088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902547362559 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703524107007 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.hi) - (1 : Rat)) = N3.frac (1703524107007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (462437696271870839181 : Int) * (1703524107007 : Int) * (172455284729712933923654205440000 : Int) = (787773763587913064409056732241267 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.hi) - (1 : Rat))) = N3.frac (787773763587913064409056732241267) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (1700816592595 : Int) * (1077845529560705837022838784 : Int) = (235142521609029867661328125 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082F03AtanValue.hi) = N3.frac (235142521609029867661328125) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((787773763587913064409056732241267 : Int) * 1077845529560705837022838784 + (235142521609029867661328125 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (825396567045357843234869232241267 : Int) * 172455284729712933923654205440000 * 1077845529560705837022838784 := rfl
  have hBridge77 : ((q11EdgeS002G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F03AtanValue.hi)) = N3.frac (825396567045357843234869232241267) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (34491056945942586784730841088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5262425703068 : Int) * 34491056945942586784730841088000 ≤ (165079313408877745394330098112581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29291157300971197172338556665856 rfl
  have hInt80 : (165079313408877745394330098112581 : Int) * 1099511627776 < ((5262425703068 : Int)+1) * 34491056945942586784730841088000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5199899644971389612392284422143 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F03AtanValue.lo))) = N3.frac (5262425703068) 1099511627776 := root129_rdn_cert (5262425703068 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5262425703076 : Int)-1) * 172455284729712933923654205440000 < (825396567045357843234869232241267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4823393472698588322370202632191 rfl
  have hInt84 : (825396567045357843234869232241267 : Int) * 1099511627776 ≤ (5262425703076 : Int) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167631891257014345601284002807808 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F03AtanValue.hi))) = N3.frac (5262425703076) 1099511627776 := root129_rup_cert (5262425703076 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082F03.g.lo = N3.frac (1315606425767) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5262425703068 : Int) * 274877906944 = (1315606425767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F03AtanValue.lo))) = q11EdgeS002G000082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082F03.g.hi = N3.frac (1315606425769) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5262425703076 : Int) * 274877906944 = (1315606425769 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082F03AtanValue.hi))) = q11EdgeS002G000082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082F03.l.lo = N3.frac (3902547362557) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902547362557 : Int) * 2199023255552 = (3902547362557 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.lo) = q11EdgeS002G000082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082F03.l.hi = N3.frac (3902547362559) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902547362559 : Int) * 2199023255552 = (3902547362559 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082F03LogValue.hi) = q11EdgeS002G000082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082F03.a.lo = N3.frac (1700816592593) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700816592593 : Int) * 1099511627776 = (1700816592593 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082F03AtanValue.lo = q11EdgeS002G000082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082F03.a.hi = N3.frac (1700816592595) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700816592595 : Int) * 1099511627776 = (1700816592595 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G000082F03AtanValue.hi = q11EdgeS002G000082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082F03_exact : edge (q11EdgeS002G000082X + frequencyEdge 3) q11EdgeS002G000082Y = q11EdgeS002G000082F03 := by
  rw [q11EdgeS002G000082F03U_exact]
  exact q11EdgeS002G000082F03AtU_exact

end Li2Lean.P0.Q11Data
end
