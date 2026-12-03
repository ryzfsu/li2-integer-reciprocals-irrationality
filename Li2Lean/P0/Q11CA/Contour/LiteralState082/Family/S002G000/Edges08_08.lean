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
def q11EdgeS002G000082P08U : Rat := ((89925672855133575431 : Rat) / 78423583877207845000)
def q11EdgeS002G000082P08LogArgument : Rat := ((8208955053328637256770723593405766835761 : Rat) / 6150258508145454250710873329544025000000)
def q11EdgeS002G000082P08AtanArgument : Rat := ((89925672855133575431 : Rat) / 11060217668750000000)
theorem q11EdgeS002G000082P08U_exact : q11EdgeS002G000082X - pinnedEdge 8 = q11EdgeS002G000082P08U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (40 : Int) * 78423583877207845000) * (78423583877207845000 : Int) = (89925672855133575431 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 8) = N3.frac (89925672855133575431) (78423583877207845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P08U = N3.frac (89925672855133575431) (78423583877207845000) := rfl
  have hInt9 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89925672855133575431 : Int) * 78423583877207845000 = (89925672855133575431 : Int) * 78423583877207845000 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 8) = q11EdgeS002G000082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P08LogArgument_exact : q11EdgeS002G000082P08U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P08LogArgument := by
  have hBridge1 : q11EdgeS002G000082P08U = N3.frac (89925672855133575431) (78423583877207845000) := rfl
  have hInt2 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89925672855133575431 : Int) * (89925672855133575431 : Int) * (6150258508145454250710873329544025000000 : Int) = (8086626638448507572044161093405766835761 : Int) * 78423583877207845000 * 78423583877207845000 := rfl
  have hBridge6 : (q11EdgeS002G000082P08U * q11EdgeS002G000082P08U) = N3.frac (8086626638448507572044161093405766835761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08U ^ 2) = (q11EdgeS002G000082P08U * q11EdgeS002G000082P08U) := pow_two q11EdgeS002G000082P08U
  have hBridge8 : (q11EdgeS002G000082P08U ^ 2) = N3.frac (8086626638448507572044161093405766835761) (6150258508145454250710873329544025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((8086626638448507572044161093405766835761 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 6150258508145454250710873329544025000000) * (6150258508145454250710873329544025000000 : Int) = (8208955053328637256770723593405766835761 : Int) * 6150258508145454250710873329544025000000 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P08U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (8208955053328637256770723593405766835761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P08LogArgument = N3.frac (8208955053328637256770723593405766835761) (6150258508145454250710873329544025000000) := rfl
  have hInt23 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8208955053328637256770723593405766835761 : Int) * 6150258508145454250710873329544025000000 = (8208955053328637256770723593405766835761 : Int) * 6150258508145454250710873329544025000000 := rfl
  have hBridge26 : ((q11EdgeS002G000082P08U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P08AtanArgument_exact : q11EdgeS002G000082P08U / q11EdgeS002G000082Y = q11EdgeS002G000082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P08U = N3.frac (89925672855133575431) (78423583877207845000) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89925672855133575431 : Int) * 15684716775441569 * (11060217668750000000 : Int) = (89925672855133575431 : Int) * 78423583877207845000 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P08U / q11EdgeS002G000082Y) = N3.frac (89925672855133575431) (11060217668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P08AtanArgument = N3.frac (89925672855133575431) (11060217668750000000) := rfl
  have hInt10 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89925672855133575431 : Int) * 11060217668750000000 = (89925672855133575431 : Int) * 11060217668750000000 := rfl
  have hBridge13 : (q11EdgeS002G000082P08U / q11EdgeS002G000082Y) = q11EdgeS002G000082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P08LogK : Int := 1
def q11EdgeS002G000082P08LogDown : Rat := ((733777411231 : Rat) / 1099511627776)
def q11EdgeS002G000082P08LogUp : Rat := ((22930544101 : Rat) / 34359738368)
def q11EdgeS002G000082P08LogY : Rat := ((-365734216545 : Rat) / 1833289039007)
theorem q11EdgeS002G000082P08LogK_exact : logRed q11EdgeS002G000082P08LogArgument = q11EdgeS002G000082P08LogK := by
  have hBridge1 : q11EdgeS002G000082P08LogArgument = N3.frac (8208955053328637256770723593405766835761) (6150258508145454250710873329544025000000) := rfl
  have hInt2 : (6150258508145454250710873329544025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-277456561794571422072733017576088874159 : Int) * 8208955053328637256770723593405766835761 + (370330522205892006045697369838887812734 : Int) * 6150258508145454250710873329544025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P08LogArgument.num = (8208955053328637256770723593405766835761 : Int) ∧ q11EdgeS002G000082P08LogArgument.den = (6150258508145454250710873329544025000000 : Nat) := N3.canonical hInt2 (-277456561794571422072733017576088874159) (370330522205892006045697369838887812734) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8208955053328637256770723593405766835761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8208955053328637256770723593405766835761 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8208955053328637256770723593405766835761 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6150258508145454250710873329544025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6150258508145454250710873329544025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6150258508145454250710873329544025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8208955053328637256770723593405766835761 : Int) * 1 * (6150258508145454250710873329544025000000 : Int) = (8208955053328637256770723593405766835761 : Int) * 6150258508145454250710873329544025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P08LogArgument / pow2z (0 : Int)) = N3.frac (8208955053328637256770723593405766835761) (6150258508145454250710873329544025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt41 : (4 : Int) * 6150258508145454250710873329544025000000 < (8208955053328637256770723593405766835761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25831127404094767468677462041200507282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G000082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8208955053328637256770723593405766835761 : Int) - (Nat.log2 6150258508145454250710873329544025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G000082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G000082P08LogDown_exact : rdn (q11EdgeS002G000082P08LogArgument / pow2z q11EdgeS002G000082P08LogK) = q11EdgeS002G000082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogArgument = N3.frac (8208955053328637256770723593405766835761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12300517016290908501421746659088050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8208955053328637256770723593405766835761 : Int) * 1 * (12300517016290908501421746659088050000000 : Int) = (8208955053328637256770723593405766835761 : Int) * 6150258508145454250710873329544025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P08LogArgument / pow2z q11EdgeS002G000082P08LogK) = N3.frac (8208955053328637256770723593405766835761) (12300517016290908501421746659088050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12300517016290908501421746659088050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733777411231 : Int) * 12300517016290908501421746659088050000000 ≤ (8208955053328637256770723593405766835761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8583743493478628974990244965204407697536 rfl
  have hInt18 : (8208955053328637256770723593405766835761 : Int) * 1099511627776 < ((733777411231 : Int)+1) * 12300517016290908501421746659088050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3716773522812279526431501693883642302463 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P08LogArgument / pow2z q11EdgeS002G000082P08LogK)) = N3.frac (733777411231) 1099511627776 := root129_rdn_cert (733777411231 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P08LogDown = N3.frac (733777411231) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733777411231 : Int) * 1099511627776 = (733777411231 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P08LogArgument / pow2z q11EdgeS002G000082P08LogK)) = q11EdgeS002G000082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P08LogUp_exact : rup (q11EdgeS002G000082P08LogArgument / pow2z q11EdgeS002G000082P08LogK) = q11EdgeS002G000082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G000082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogArgument = N3.frac (8208955053328637256770723593405766835761) (6150258508145454250710873329544025000000) := rfl
  have hInt10 : (6150258508145454250710873329544025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12300517016290908501421746659088050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8208955053328637256770723593405766835761 : Int) * 1 * (12300517016290908501421746659088050000000 : Int) = (8208955053328637256770723593405766835761 : Int) * 6150258508145454250710873329544025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P08LogArgument / pow2z q11EdgeS002G000082P08LogK) = N3.frac (8208955053328637256770723593405766835761) (12300517016290908501421746659088050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12300517016290908501421746659088050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733777411232 : Int)-1) * 12300517016290908501421746659088050000000 < (8208955053328637256770723593405766835761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8583743493478628974990244965204407697535 rfl
  have hInt18 : (8208955053328637256770723593405766835761 : Int) * 1099511627776 ≤ (733777411232 : Int) * 12300517016290908501421746659088050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3716773522812279526431501693883642302464 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P08LogArgument / pow2z q11EdgeS002G000082P08LogK)) = N3.frac (733777411232) 1099511627776 := root129_rup_cert (733777411232 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P08LogUp = N3.frac (22930544101) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733777411232 : Int) * 34359738368 = (22930544101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P08LogArgument / pow2z q11EdgeS002G000082P08LogK)) = q11EdgeS002G000082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P08LogY_exact : logCoordinate q11EdgeS002G000082P08LogDown = q11EdgeS002G000082P08LogY := by
  have hBridge1 : q11EdgeS002G000082P08LogDown = N3.frac (733777411231) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733777411231 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365734216545 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P08LogDown - (1 : Rat)) = N3.frac (-365734216545) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733777411231 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833289039007 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P08LogDown + (1 : Rat)) = N3.frac (1833289039007) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365734216545 : Int) * 1099511627776 * (1833289039007 : Int) = (-365734216545 : Int) * 1099511627776 * (1833289039007 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P08LogDown - (1 : Rat)) / (q11EdgeS002G000082P08LogDown + (1 : Rat))) = N3.frac (-365734216545) (1833289039007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P08LogDown = ((q11EdgeS002G000082P08LogDown - (1 : Rat)) / (q11EdgeS002G000082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P08LogDown = N3.frac (-365734216545) (1833289039007) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt23 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365734216545 : Int) * 1833289039007 = (-365734216545 : Int) * 1833289039007 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P08LogDown = q11EdgeS002G000082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P08LogH0 : Rat := ((33470596952561948867165361424415679650535158838585429901376740735502424094244522844308857850943316737415342845883620395317148 : Rat) / 33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173)
def q11EdgeS002G000082P08LogH1 : Rat := ((10066628396647098725496239168581205625538279616015890628236993483280401455734454495039316397815189997 : Rat) / 29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031)
def q11EdgeS002G000082P08LogH2 : Rat := ((3009079492902106085866788578370567157685459378747402013327707125162096458848 : Rat) / 14616600622524493765672733946775118317790622750008487741874840026103092924865)
def q11EdgeS002G000082P08LogH3 : Rat := ((128227266291982148505008318353276039533244868662711 : Rat) / 869790164911597851462925059648754748966979634300877)
def q11EdgeS002G000082P08LogH4 : Rat := ((38174289360341369808639764 : Rat) / 332733921353777747187058851)
def q11EdgeS002G000082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P08LogP1 : Rat := ((133761517151784951737025 : Rat) / 3360948700543209567546049)
def q11EdgeS002G000082P08LogP2 : Rat := ((17892143470747259827271169707661008564755850625 : Rat) / 11295976167683088980037987787646165570999735510401)
def q11EdgeS002G000082P08LogP3 : Rat := ((2393280255744556731268249438255305159356279677626300076518125181890625 : Rat) / 37965196422141542248500607653961346279975643506515552576298285782085955649)
def q11EdgeS002G000082P08LogP4 : Rat := ((320128797977803800978364771257830785117763274488621244817646285153714623319030815167312890625 : Rat) / 127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801)
def q11EdgeS002G000082P08LogP5 : Rat := ((42820913701488302897924932331511139228228388864179339194511158553756964489351491690405450963024408578872767587890625 : Rat) / 428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249)
def q11EdgeS002G000082P08LogP6 : Rat := ((5727790382536730872897649704059387184525895792281356580958805599051090759280604228729210406652637507214475706515928226484193240449462890625 : Rat) / 1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201)
theorem q11EdgeS002G000082P08LogH6_exact : hsum (q11EdgeS002G000082P08LogY ^ 2) 6 0 = q11EdgeS002G000082P08LogH6 := by
  have hBridge1 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt2 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge6 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge8 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P08LogH5_exact : hsum (q11EdgeS002G000082P08LogY ^ 2) 5 1 = q11EdgeS002G000082P08LogH5 := by
  have hBridge1 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt2 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge6 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge8 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133761517151784951737025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3360948700543209567546049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH6)) = q11EdgeS002G000082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 5 0 q11EdgeS002G000082P08LogH6 q11EdgeS002G000082P08LogH5 q11EdgeS002G000082P08LogH6_exact hBridge32
theorem q11EdgeS002G000082P08LogH4_exact : hsum (q11EdgeS002G000082P08LogY ^ 2) 4 2 = q11EdgeS002G000082P08LogH4 := by
  have hBridge1 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt2 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge6 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge8 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogH4 = N3.frac (38174289360341369808639764) (332733921353777747187058851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36970435705975305243006539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133761517151784951737025 : Int) * (1 : Int) * (36970435705975305243006539 : Int) = (133761517151784951737025 : Int) * 3360948700543209567546049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH5) = N3.frac (133761517151784951737025) (36970435705975305243006539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36970435705975305243006539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332733921353777747187058851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36970435705975305243006539 + (133761517151784951737025 : Int) * 9) * (332733921353777747187058851 : Int) = (38174289360341369808639764 : Int) * 9 * 36970435705975305243006539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH5)) = N3.frac (38174289360341369808639764) (332733921353777747187058851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332733921353777747187058851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332733921353777747187058851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38174289360341369808639764 : Int) * 332733921353777747187058851 = (38174289360341369808639764 : Int) * 332733921353777747187058851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH5)) = q11EdgeS002G000082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 4 1 q11EdgeS002G000082P08LogH5 q11EdgeS002G000082P08LogH4 q11EdgeS002G000082P08LogH5_exact hBridge32
theorem q11EdgeS002G000082P08LogH3_exact : hsum (q11EdgeS002G000082P08LogY ^ 2) 3 3 = q11EdgeS002G000082P08LogH3 := by
  have hBridge1 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt2 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge6 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge8 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogH3 = N3.frac (128227266291982148505008318353276039533244868662711) (869790164911597851462925059648754748966979634300877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P08LogH4 = N3.frac (38174289360341369808639764) (332733921353777747187058851) := rfl
  have hInt19 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332733921353777747187058851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124255737844513978780417865664107821280997090614411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133761517151784951737025 : Int) * (38174289360341369808639764 : Int) * (124255737844513978780417865664107821280997090614411 : Int) = (567361206781167103512921812738316893178254006900 : Int) * 3360948700543209567546049 * 332733921353777747187058851 := rfl
  have hBridge23 : ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH4) = N3.frac (567361206781167103512921812738316893178254006900) (124255737844513978780417865664107821280997090614411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124255737844513978780417865664107821280997090614411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (869790164911597851462925059648754748966979634300877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124255737844513978780417865664107821280997090614411 + (567361206781167103512921812738316893178254006900 : Int) * 7) * (869790164911597851462925059648754748966979634300877 : Int) = (128227266291982148505008318353276039533244868662711 : Int) * 7 * 124255737844513978780417865664107821280997090614411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH4)) = N3.frac (128227266291982148505008318353276039533244868662711) (869790164911597851462925059648754748966979634300877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (869790164911597851462925059648754748966979634300877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (869790164911597851462925059648754748966979634300877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128227266291982148505008318353276039533244868662711 : Int) * 869790164911597851462925059648754748966979634300877 = (128227266291982148505008318353276039533244868662711 : Int) * 869790164911597851462925059648754748966979634300877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH4)) = q11EdgeS002G000082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 3 2 q11EdgeS002G000082P08LogH4 q11EdgeS002G000082P08LogH3 q11EdgeS002G000082P08LogH4_exact hBridge32
theorem q11EdgeS002G000082P08LogH2_exact : hsum (q11EdgeS002G000082P08LogY ^ 2) 2 4 = q11EdgeS002G000082P08LogH2 := by
  have hBridge1 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt2 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge6 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge8 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogH2 = N3.frac (3009079492902106085866788578370567157685459378747402013327707125162096458848) (14616600622524493765672733946775118317790622750008487741874840026103092924865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P08LogH3 = N3.frac (128227266291982148505008318353276039533244868662711) (869790164911597851462925059648754748966979634300877) := rfl
  have hInt19 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (869790164911597851462925059648754748966979634300877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2923320124504898753134546789355023663558124550001697548374968005220618584973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133761517151784951737025 : Int) * (128227266291982148505008318353276039533244868662711 : Int) * (2923320124504898753134546789355023663558124550001697548374968005220618584973 : Int) = (17151873679441466546448357803108698825466965749140892990547823988295574775 : Int) * 3360948700543209567546049 * 869790164911597851462925059648754748966979634300877 := rfl
  have hBridge23 : ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH3) = N3.frac (17151873679441466546448357803108698825466965749140892990547823988295574775) (2923320124504898753134546789355023663558124550001697548374968005220618584973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2923320124504898753134546789355023663558124550001697548374968005220618584973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14616600622524493765672733946775118317790622750008487741874840026103092924865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2923320124504898753134546789355023663558124550001697548374968005220618584973 + (17151873679441466546448357803108698825466965749140892990547823988295574775 : Int) * 5) * (14616600622524493765672733946775118317790622750008487741874840026103092924865 : Int) = (3009079492902106085866788578370567157685459378747402013327707125162096458848 : Int) * 5 * 2923320124504898753134546789355023663558124550001697548374968005220618584973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH3)) = N3.frac (3009079492902106085866788578370567157685459378747402013327707125162096458848) (14616600622524493765672733946775118317790622750008487741874840026103092924865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14616600622524493765672733946775118317790622750008487741874840026103092924865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14616600622524493765672733946775118317790622750008487741874840026103092924865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3009079492902106085866788578370567157685459378747402013327707125162096458848 : Int) * 14616600622524493765672733946775118317790622750008487741874840026103092924865 = (3009079492902106085866788578370567157685459378747402013327707125162096458848 : Int) * 14616600622524493765672733946775118317790622750008487741874840026103092924865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH3)) = q11EdgeS002G000082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 2 3 q11EdgeS002G000082P08LogH3 q11EdgeS002G000082P08LogH2 q11EdgeS002G000082P08LogH3_exact hBridge32
theorem q11EdgeS002G000082P08LogH1_exact : hsum (q11EdgeS002G000082P08LogY ^ 2) 1 5 = q11EdgeS002G000082P08LogH1 := by
  have hBridge1 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt2 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge6 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge8 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogH1 = N3.frac (10066628396647098725496239168581205625538279616015890628236993483280401455734454495039316397815189997) (29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P08LogH2 = N3.frac (3009079492902106085866788578370567157685459378747402013327707125162096458848) (14616600622524493765672733946775118317790622750008487741874840026103092924865) := rfl
  have hInt19 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14616600622524493765672733946775118317790622750008487741874840026103092924865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9825128973726553068610144128506773133942064834102974205604778156609436114708192750398049594396921677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133761517151784951737025 : Int) * (3009079492902106085866788578370567157685459378747402013327707125162096458848 : Int) * (9825128973726553068610144128506773133942064834102974205604778156609436114708192750398049594396921677 : Int) = (80499807640181885628698346691477497198738260637638807544071775556988447008753914880422267806089440 : Int) * 3360948700543209567546049 * 14616600622524493765672733946775118317790622750008487741874840026103092924865 := rfl
  have hBridge23 : ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH2) = N3.frac (80499807640181885628698346691477497198738260637638807544071775556988447008753914880422267806089440) (9825128973726553068610144128506773133942064834102974205604778156609436114708192750398049594396921677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9825128973726553068610144128506773133942064834102974205604778156609436114708192750398049594396921677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9825128973726553068610144128506773133942064834102974205604778156609436114708192750398049594396921677 + (80499807640181885628698346691477497198738260637638807544071775556988447008753914880422267806089440 : Int) * 3) * (29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031 : Int) = (10066628396647098725496239168581205625538279616015890628236993483280401455734454495039316397815189997 : Int) * 3 * 9825128973726553068610144128506773133942064834102974205604778156609436114708192750398049594396921677 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH2)) = N3.frac (10066628396647098725496239168581205625538279616015890628236993483280401455734454495039316397815189997) (29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10066628396647098725496239168581205625538279616015890628236993483280401455734454495039316397815189997 : Int) * 29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031 = (10066628396647098725496239168581205625538279616015890628236993483280401455734454495039316397815189997 : Int) * 29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH2)) = q11EdgeS002G000082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 1 4 q11EdgeS002G000082P08LogH2 q11EdgeS002G000082P08LogH1 q11EdgeS002G000082P08LogH2_exact hBridge32
theorem q11EdgeS002G000082P08LogH0_exact : hsum (q11EdgeS002G000082P08LogY ^ 2) 0 6 = q11EdgeS002G000082P08LogH0 := by
  have hBridge1 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt2 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge6 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge8 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P08LogH0 = N3.frac (33470596952561948867165361424415679650535158838585429901376740735502424094244522844308857850943316737415342845883620395317148) (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P08LogH1 = N3.frac (10066628396647098725496239168581205625538279616015890628236993483280401455734454495039316397815189997) (29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031) := rfl
  have hInt19 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133761517151784951737025 : Int) * (10066628396647098725496239168581205625538279616015890628236993483280401455734454495039316397815189997 : Int) * (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 : Int) = (448842495646252114836929589121559284402392977208426074280894864021707899203818052885882887822898002121390912616691851512975 : Int) * 3360948700543209567546049 * 29475386921179659205830432385520319401826194502308922616814334469828308344124578251194148783190765031 := rfl
  have hBridge23 : ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH1) = N3.frac (448842495646252114836929589121559284402392977208426074280894864021707899203818052885882887822898002121390912616691851512975) (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 + (448842495646252114836929589121559284402392977208426074280894864021707899203818052885882887822898002121390912616691851512975 : Int) * 1) * (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 : Int) = (33470596952561948867165361424415679650535158838585429901376740735502424094244522844308857850943316737415342845883620395317148 : Int) * 1 * 33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH1)) = N3.frac (33470596952561948867165361424415679650535158838585429901376740735502424094244522844308857850943316737415342845883620395317148) (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33470596952561948867165361424415679650535158838585429901376740735502424094244522844308857850943316737415342845883620395317148 : Int) * 33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 = (33470596952561948867165361424415679650535158838585429901376740735502424094244522844308857850943316737415342845883620395317148 : Int) * 33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P08LogY ^ 2) * q11EdgeS002G000082P08LogH1)) = q11EdgeS002G000082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 0 5 q11EdgeS002G000082P08LogH1 q11EdgeS002G000082P08LogH0 q11EdgeS002G000082P08LogH1_exact hBridge32
theorem q11EdgeS002G000082P08LogP0_exact : (q11EdgeS002G000082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P08LogP0 := by
  have hBridge1 : q11EdgeS002G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P08LogP1_exact : (q11EdgeS002G000082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P08LogP1 := by
  have hBridge1 : q11EdgeS002G000082P08LogP1 = N3.frac (133761517151784951737025) (3360948700543209567546049) := rfl
  have hBridge2 : q11EdgeS002G000082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt4 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge8 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge10 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133761517151784951737025 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1 * 3360948700543209567546049 := rfl
  have hBridge15 : (q11EdgeS002G000082P08LogP0 * (q11EdgeS002G000082P08LogY ^ 2)) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133761517151784951737025 : Int) * 3360948700543209567546049 = (133761517151784951737025 : Int) * 3360948700543209567546049 := rfl
  have hBridge19 : (q11EdgeS002G000082P08LogP0 * (q11EdgeS002G000082P08LogY ^ 2)) = q11EdgeS002G000082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 0 q11EdgeS002G000082P08LogP0 q11EdgeS002G000082P08LogP1 q11EdgeS002G000082P08LogP0_exact hBridge19
theorem q11EdgeS002G000082P08LogP2_exact : (q11EdgeS002G000082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P08LogP2 := by
  have hBridge1 : q11EdgeS002G000082P08LogP2 = N3.frac (17892143470747259827271169707661008564755850625) (11295976167683088980037987787646165570999735510401) := rfl
  have hBridge2 : q11EdgeS002G000082P08LogP1 = N3.frac (133761517151784951737025) (3360948700543209567546049) := rfl
  have hBridge3 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt4 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge8 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge10 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge9.trans hBridge8
  have hInt11 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11295976167683088980037987787646165570999735510401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133761517151784951737025 : Int) * (133761517151784951737025 : Int) * (11295976167683088980037987787646165570999735510401 : Int) = (17892143470747259827271169707661008564755850625 : Int) * 3360948700543209567546049 * 3360948700543209567546049 := rfl
  have hBridge15 : (q11EdgeS002G000082P08LogP1 * (q11EdgeS002G000082P08LogY ^ 2)) = N3.frac (17892143470747259827271169707661008564755850625) (11295976167683088980037987787646165570999735510401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11295976167683088980037987787646165570999735510401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11295976167683088980037987787646165570999735510401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17892143470747259827271169707661008564755850625 : Int) * 11295976167683088980037987787646165570999735510401 = (17892143470747259827271169707661008564755850625 : Int) * 11295976167683088980037987787646165570999735510401 := rfl
  have hBridge19 : (q11EdgeS002G000082P08LogP1 * (q11EdgeS002G000082P08LogY ^ 2)) = q11EdgeS002G000082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 1 q11EdgeS002G000082P08LogP1 q11EdgeS002G000082P08LogP2 q11EdgeS002G000082P08LogP1_exact hBridge19
theorem q11EdgeS002G000082P08LogP3_exact : (q11EdgeS002G000082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P08LogP3 := by
  have hBridge1 : q11EdgeS002G000082P08LogP3 = N3.frac (2393280255744556731268249438255305159356279677626300076518125181890625) (37965196422141542248500607653961346279975643506515552576298285782085955649) := rfl
  have hBridge2 : q11EdgeS002G000082P08LogP2 = N3.frac (17892143470747259827271169707661008564755850625) (11295976167683088980037987787646165570999735510401) := rfl
  have hBridge3 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt4 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge8 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge10 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge9.trans hBridge8
  have hInt11 : (11295976167683088980037987787646165570999735510401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37965196422141542248500607653961346279975643506515552576298285782085955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17892143470747259827271169707661008564755850625 : Int) * (133761517151784951737025 : Int) * (37965196422141542248500607653961346279975643506515552576298285782085955649 : Int) = (2393280255744556731268249438255305159356279677626300076518125181890625 : Int) * 11295976167683088980037987787646165570999735510401 * 3360948700543209567546049 := rfl
  have hBridge15 : (q11EdgeS002G000082P08LogP2 * (q11EdgeS002G000082P08LogY ^ 2)) = N3.frac (2393280255744556731268249438255305159356279677626300076518125181890625) (37965196422141542248500607653961346279975643506515552576298285782085955649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37965196422141542248500607653961346279975643506515552576298285782085955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37965196422141542248500607653961346279975643506515552576298285782085955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2393280255744556731268249438255305159356279677626300076518125181890625 : Int) * 37965196422141542248500607653961346279975643506515552576298285782085955649 = (2393280255744556731268249438255305159356279677626300076518125181890625 : Int) * 37965196422141542248500607653961346279975643506515552576298285782085955649 := rfl
  have hBridge19 : (q11EdgeS002G000082P08LogP2 * (q11EdgeS002G000082P08LogY ^ 2)) = q11EdgeS002G000082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 2 q11EdgeS002G000082P08LogP2 q11EdgeS002G000082P08LogP3 q11EdgeS002G000082P08LogP2_exact hBridge19
theorem q11EdgeS002G000082P08LogP4_exact : (q11EdgeS002G000082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P08LogP4 := by
  have hBridge1 : q11EdgeS002G000082P08LogP4 = N3.frac (320128797977803800978364771257830785117763274488621244817646285153714623319030815167312890625) (127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801) := rfl
  have hBridge2 : q11EdgeS002G000082P08LogP3 = N3.frac (2393280255744556731268249438255305159356279677626300076518125181890625) (37965196422141542248500607653961346279975643506515552576298285782085955649) := rfl
  have hBridge3 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt4 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge8 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge10 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge9.trans hBridge8
  have hInt11 : (37965196422141542248500607653961346279975643506515552576298285782085955649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2393280255744556731268249438255305159356279677626300076518125181890625 : Int) * (133761517151784951737025 : Int) * (127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801 : Int) = (320128797977803800978364771257830785117763274488621244817646285153714623319030815167312890625 : Int) * 37965196422141542248500607653961346279975643506515552576298285782085955649 * 3360948700543209567546049 := rfl
  have hBridge15 : (q11EdgeS002G000082P08LogP3 * (q11EdgeS002G000082P08LogY ^ 2)) = N3.frac (320128797977803800978364771257830785117763274488621244817646285153714623319030815167312890625) (127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320128797977803800978364771257830785117763274488621244817646285153714623319030815167312890625 : Int) * 127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801 = (320128797977803800978364771257830785117763274488621244817646285153714623319030815167312890625 : Int) * 127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801 := rfl
  have hBridge19 : (q11EdgeS002G000082P08LogP3 * (q11EdgeS002G000082P08LogY ^ 2)) = q11EdgeS002G000082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 3 q11EdgeS002G000082P08LogP3 q11EdgeS002G000082P08LogP4 q11EdgeS002G000082P08LogP3_exact hBridge19
theorem q11EdgeS002G000082P08LogP5_exact : (q11EdgeS002G000082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P08LogP5 := by
  have hBridge1 : q11EdgeS002G000082P08LogP5 = N3.frac (42820913701488302897924932331511139228228388864179339194511158553756964489351491690405450963024408578872767587890625) (428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249) := rfl
  have hBridge2 : q11EdgeS002G000082P08LogP4 = N3.frac (320128797977803800978364771257830785117763274488621244817646285153714623319030815167312890625) (127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801) := rfl
  have hBridge3 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt4 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge8 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge10 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge9.trans hBridge8
  have hInt11 : (127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320128797977803800978364771257830785117763274488621244817646285153714623319030815167312890625 : Int) * (133761517151784951737025 : Int) * (428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249 : Int) = (42820913701488302897924932331511139228228388864179339194511158553756964489351491690405450963024408578872767587890625 : Int) * 127599077580864325566365508162425625116130712131207457215646469566356313178028477277896747979180801 * 3360948700543209567546049 := rfl
  have hBridge15 : (q11EdgeS002G000082P08LogP4 * (q11EdgeS002G000082P08LogY ^ 2)) = N3.frac (42820913701488302897924932331511139228228388864179339194511158553756964489351491690405450963024408578872767587890625) (428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42820913701488302897924932331511139228228388864179339194511158553756964489351491690405450963024408578872767587890625 : Int) * 428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249 = (42820913701488302897924932331511139228228388864179339194511158553756964489351491690405450963024408578872767587890625 : Int) * 428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249 := rfl
  have hBridge19 : (q11EdgeS002G000082P08LogP4 * (q11EdgeS002G000082P08LogY ^ 2)) = q11EdgeS002G000082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 4 q11EdgeS002G000082P08LogP4 q11EdgeS002G000082P08LogP5 q11EdgeS002G000082P08LogP4_exact hBridge19
theorem q11EdgeS002G000082P08LogP6_exact : (q11EdgeS002G000082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P08LogP6 := by
  have hBridge1 : q11EdgeS002G000082P08LogP6 = N3.frac (5727790382536730872897649704059387184525895792281356580958805599051090759280604228729210406652637507214475706515928226484193240449462890625) (1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201) := rfl
  have hBridge2 : q11EdgeS002G000082P08LogP5 = N3.frac (42820913701488302897924932331511139228228388864179339194511158553756964489351491690405450963024408578872767587890625) (428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249) := rfl
  have hBridge3 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hInt4 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge8 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge10 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge9.trans hBridge8
  have hInt11 : (428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42820913701488302897924932331511139228228388864179339194511158553756964489351491690405450963024408578872767587890625 : Int) * (133761517151784951737025 : Int) * (1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201 : Int) = (5727790382536730872897649704059387184525895792281356580958805599051090759280604228729210406652637507214475706515928226484193240449462890625 : Int) * 428853953985918139640628984873949615144581374823077971780465530798450859675853308979519155365200243315505869263206864205249 * 3360948700543209567546049 := rfl
  have hBridge15 : (q11EdgeS002G000082P08LogP5 * (q11EdgeS002G000082P08LogY ^ 2)) = N3.frac (5727790382536730872897649704059387184525895792281356580958805599051090759280604228729210406652637507214475706515928226484193240449462890625) (1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5727790382536730872897649704059387184525895792281356580958805599051090759280604228729210406652637507214475706515928226484193240449462890625 : Int) * 1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201 = (5727790382536730872897649704059387184525895792281356580958805599051090759280604228729210406652637507214475706515928226484193240449462890625 : Int) * 1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201 := rfl
  have hBridge19 : (q11EdgeS002G000082P08LogP5 * (q11EdgeS002G000082P08LogY ^ 2)) = q11EdgeS002G000082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08LogY ^ 2) 5 q11EdgeS002G000082P08LogP5 q11EdgeS002G000082P08LogP6 q11EdgeS002G000082P08LogP5_exact hBridge19
def q11EdgeS002G000082P08LogPositive : QI := ⟨((317463665473 : Rat) / 1099511627776), ((317463669107 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P08LogPositive_exact : logPos q11EdgeS002G000082P08LogArgument q11EdgeS002G000082P08LogK = q11EdgeS002G000082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P08LogArgument q11EdgeS002G000082P08LogK q11EdgeS002G000082P08LogDown q11EdgeS002G000082P08LogUp q11EdgeS002G000082P08LogY q11EdgeS002G000082P08LogH0 q11EdgeS002G000082P08LogP6 q11EdgeS002G000082P08LogPositive
    q11EdgeS002G000082P08LogDown_exact q11EdgeS002G000082P08LogUp_exact q11EdgeS002G000082P08LogY_exact q11EdgeS002G000082P08LogH0_exact q11EdgeS002G000082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P08LogDown = N3.frac (733777411231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G000082P08LogUp = N3.frac (22930544101) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G000082P08LogY = N3.frac (-365734216545) (1833289039007) := rfl
  have hBridge7 : q11EdgeS002G000082P08LogH0 = N3.frac (33470596952561948867165361424415679650535158838585429901376740735502424094244522844308857850943316737415342845883620395317148) (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173) := rfl
  have hBridge8 : q11EdgeS002G000082P08LogP6 = N3.frac (5727790382536730872897649704059387184525895792281356580958805599051090759280604228729210406652637507214475706515928226484193240449462890625) (1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733777411231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733777411230 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833289039007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833289039006 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365734216545 : Int) * 1 < (0 : Int) * 1833289039007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365734216544 rfl
  have hBridge16 : q11EdgeS002G000082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082P08LogY) = N3.frac (365734216545) (1833289039007) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365734216545) (1833289039007))
  have hInt18 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365734216545 : Int) * (33470596952561948867165361424415679650535158838585429901376740735502424094244522844308857850943316737415342845883620395317148 : Int) * (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 : Int) = (-12241342553738708899511073735520433831402175707807174321032038889784566143056851806120655138118526336162385904001816583529500310583813660 : Int) * 1833289039007 * 33021754456915696752328431835294120366132765861377003827095845871480716195040704791422974963120418735293951933266928543804173 := rfl
  have hBridge22 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0) = N3.frac (-12241342553738708899511073735520433831402175707807174321032038889784566143056851806120655138118526336162385904001816583529500310583813660) (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12241342553738708899511073735520433831402175707807174321032038889784566143056851806120655138118526336162385904001816583529500310583813660 : Int) * (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 : Int) = (-24482685107477417799022147471040867662804351415614348642064077779569132286113703612241310276237052672324771808003633167059000621167627320 : Int) * 1 * 60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) = N3.frac (-24482685107477417799022147471040867662804351415614348642064077779569132286113703612241310276237052672324771808003633167059000621167627320) (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2642422411615746540295390759465136885975048229067334318887470223748955668908453971047545287124369391351569915558857495432360215851935009848070973137742690917407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365734216545 : Int) * (5727790382536730872897649704059387184525895792281356580958805599051090759280604228729210406652637507214475706515928226484193240449462890625 : Int) * (2642422411615746540295390759465136885975048229067334318887470223748955668908453971047545287124369391351569915558857495432360215851935009848070973137742690917407 : Int) = (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625 : Int) * 1833289039007 * 1441356139371788960616694243346108843599334620339776643668184712930735182297644678587674561651189618780026747450267883372322033867965953409595011201 := rfl
  have hBridge32 : ((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) = N3.frac (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625) (2642422411615746540295390759465136885975048229067334318887470223748955668908453971047545287124369391351569915558857495432360215851935009848070973137742690917407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833289039007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365734216545 : Int) * (-365734216545 : Int) * (3360948700543209567546049 : Int) = (133761517151784951737025 : Int) * 1833289039007 * 1833289039007 := rfl
  have hBridge37 : (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) = N3.frac (133761517151784951737025) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082P08LogY ^ 2) = (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogY) := pow_two q11EdgeS002G000082P08LogY
  have hBridge39 : (q11EdgeS002G000082P08LogY ^ 2) = N3.frac (133761517151784951737025) (3360948700543209567546049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3360948700543209567546049 - (133761517151784951737025 : Int) * 1) * (3360948700543209567546049 : Int) = (3227187183391424615809024 : Int) * 1 * 3360948700543209567546049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2)) = N3.frac (3227187183391424615809024) (3360948700543209567546049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2642422411615746540295390759465136885975048229067334318887470223748955668908453971047545287124369391351569915558857495432360215851935009848070973137742690917407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3360948700543209567546049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2537257334065924384355742887488958140016855779876501747947430253539278256535826296195093646064528587625746559129219223284794671872403887896101874543412832632832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3227187183391424615809024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625 : Int) * 3360948700543209567546049 * (2537257334065924384355742887488958140016855779876501747947430253539278256535826296195093646064528587625746559129219223284794671872403887896101874543412832632832 : Int) = (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625 : Int) * 2642422411615746540295390759465136885975048229067334318887470223748955668908453971047545287124369391351569915558857495432360215851935009848070973137742690917407 * (3227187183391424615809024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))) = N3.frac (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625) (2537257334065924384355742887488958140016855779876501747947430253539278256535826296195093646064528587625746559129219223284794671872403887896101874543412832632832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2537257334065924384355742887488958140016855779876501747947430253539278256535826296195093646064528587625746559129219223284794671872403887896101874543412832632832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625 : Int) * (1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416 : Int) = (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625 : Int) * 1 * 2537257334065924384355742887488958140016855779876501747947430253539278256535826296195093646064528587625746559129219223284794671872403887896101874543412832632832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2)))) = N3.frac (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625) (1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G000082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G000082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G000082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((22930544101 : Int) * 1099511627776 - (733777411231 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G000082P08LogUp - q11EdgeS002G000082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733777411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733777411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733777411231 : Int) = (1 : Int) * 1099511627776 * (733777411231 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082P08LogUp - q11EdgeS002G000082P08LogDown) / q11EdgeS002G000082P08LogDown) = N3.frac (1) (733777411231) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24482685107477417799022147471040867662804351415614348642064077779569132286113703612241310276237052672324771808003633167059000621167627320 : Int) * 1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416 - (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625 : Int) * 60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211) * (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) = (-39505103958232980360565400877948240262604281930019693054672131305850789674055467774335046300396326159076343162795996468652482247520293916605361701963475992545965 : Int) * 60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 * 1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) = N3.frac (-39505103958232980360565400877948240262604281930019693054672131305850789674055467774335046300396326159076343162795996468652482247520293916605361701963475992545965) (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39505103958232980360565400877948240262604281930019693054672131305850789674055467774335046300396326159076343162795996468652482247520293916605361701963475992545965 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032) * (46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 : Int) = (13448985857527881649694423609126866500196928618696209682792562934418270956855215095602045283180799534487034857015752218293847466018354111006719335447652870622672023624659841647 : Int) * 97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) + ((q11EdgeS002G000082P08LogK : Rat) * L2.lo)) = N3.frac (13448985857527881649694423609126866500196928618696209682792562934418270956855215095602045283180799534487034857015752218293847466018354111006719335447652870622672023624659841647) (46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24482685107477417799022147471040867662804351415614348642064077779569132286113703612241310276237052672324771808003633167059000621167627320 : Int) * 1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416 + (2094848928091057115484735888486011078085391844854334007346748630687910074273180975408491749033563234658968057805538361476647734622169113968785400390625 : Int) * 60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211) * (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) = (-39505103635626245434542605093298913435758575904869348947104694174451500548117316336265176087488596807907605025314915566599574580116542784791318150770524332389715 : Int) * 60538420494644096884290021688969663231224925314978783923905504465408670621338275266315806146200053729246487453398177224085290223166376211 * 1268628667032962192177871443744479070008427889938250873973715126769639128267913148097546823032264293812873279564609611642397335936201943948050937271706416316416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) = N3.frac (-39505103635626245434542605093298913435758575904869348947104694174451500548117316336265176087488596807907605025314915566599574580116542784791318150770524332389715) (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733777411231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39505103635626245434542605093298913435758575904869348947104694174451500548117316336265176087488596807907605025314915566599574580116542784791318150770524332389715 : Int) * 733777411231 + (1 : Int) * 97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032) * (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) = (-39505103635493120040020496913188843092419949146462055640097781469997343904649380488025312334773398304071032852289350637403942198551892091659456069545268705916243 : Int) * 97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 * 733777411231 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) + ((q11EdgeS002G000082P08LogUp - q11EdgeS002G000082P08LogDown) / q11EdgeS002G000082P08LogDown)) = N3.frac (-39505103635493120040020496913188843092419949146462055640097781469997343904649380488025312334773398304071032852289350637403942198551892091659456069545268705916243) (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39505103635493120040020496913188843092419949146462055640097781469997343904649380488025312334773398304071032852289350637403942198551892091659456069545268705916243 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032) * (46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 : Int) = (13448986011422239483863138309883385464478978219643571773363489020547789030271955203649051975351685177210510034723486412988429113650417387794653747109418367979907895020687117713 : Int) * 97684407361538088797696101168324888390648947525245317295976064761262212876629312403511105373484350623591242526474940096464594867087549683999922169921394056364032 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) + ((q11EdgeS002G000082P08LogUp - q11EdgeS002G000082P08LogDown) / q11EdgeS002G000082P08LogDown)) + ((q11EdgeS002G000082P08LogK : Rat) * L2.hi)) = N3.frac (13448986011422239483863138309883385464478978219643571773363489020547789030271955203649051975351685177210510034723486412988429113650417387794653747109418367979907895020687117713) (46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317463665473 : Int) * 46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 ≤ (13448985857527881649694423609126866500196928618696209682792562934418270956855215095602045283180799534487034857015752218293847466018354111006719335447652870622672023624659841647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20464169499851136628989150582680479031639868901704130970561017749278279527757654659672810890597701032700490038304619854550878603593527733615448529878059418125670143591366787072 rfl
  have hInt115 : (13448985857527881649694423609126866500196928618696209682792562934418270956855215095602045283180799534487034857015752218293847466018354111006719335447652870622672023624659841647 : Int) * 1099511627776 < ((317463665473 : Int)+1) * 46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26115385707181109387368319533136060919040361966275546847725908883251080707756658276876902899096298555117294522125401477457766867544258027264030959410935397874329856408633212927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) + ((q11EdgeS002G000082P08LogK : Rat) * L2.lo))) = N3.frac (317463665473) 1099511627776 := root129_rdn_cert (317463665473 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317463669107 : Int)-1) * 46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 < (13448986011422239483863138309883385464478978219643571773363489020547789030271955203649051975351685177210510034723486412988429113650417387794653747109418367979907895020687117713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5575990140762731644841124882360798125566449428447899274203754234963934110569200607738441118733360979650874789413091222407831350552060181419123084208532020749417990614352396287 rfl
  have hInt119 : (13448986011422239483863138309883385464478978219643571773363489020547789030271955203649051975351685177210510034723486412988429113650417387794653747109418367979907895020687117713 : Int) * 1099511627776 ≤ (317463669107 : Int) * 46579555207032246016357470115816539950680230867979677818286926632529360235514312936549713789693999587817784560430021332008645471137785760879479489288994816000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41003565066269514371516345233455741825113781439531778544083172397565426124945112328811272670960638608166909771016930109600814120585725579460356405080462795250582009385647603712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) + ((q11EdgeS002G000082P08LogUp - q11EdgeS002G000082P08LogDown) / q11EdgeS002G000082P08LogDown)) + ((q11EdgeS002G000082P08LogK : Rat) * L2.hi))) = N3.frac (317463669107) 1099511627776 := root129_rup_cert (317463669107 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082P08LogPositive.lo = N3.frac (317463665473) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G000082P08LogPositive.hi = N3.frac (317463669107) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317463665473 : Int) * 1099511627776 = (317463665473 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) + ((q11EdgeS002G000082P08LogK : Rat) * L2.lo))) = q11EdgeS002G000082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317463669107 : Int) * 1099511627776 = (317463669107 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082P08LogY * q11EdgeS002G000082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P08LogY) * q11EdgeS002G000082P08LogP6) / ((1 : Rat) - (q11EdgeS002G000082P08LogY ^ 2))))) + ((q11EdgeS002G000082P08LogUp - q11EdgeS002G000082P08LogDown) / q11EdgeS002G000082P08LogDown)) + ((q11EdgeS002G000082P08LogK : Rat) * L2.hi))) = q11EdgeS002G000082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082P08LogValue : QI := ⟨((317463665473 : Rat) / 1099511627776), ((317463669107 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P08LogValue_exact : logI q11EdgeS002G000082P08LogArgument = q11EdgeS002G000082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P08LogArgument q11EdgeS002G000082P08LogK q11EdgeS002G000082P08LogPositive q11EdgeS002G000082P08LogValue q11EdgeS002G000082P08LogK_exact q11EdgeS002G000082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P08LogArgument = N3.frac (8208955053328637256770723593405766835761) (6150258508145454250710873329544025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150258508145454250710873329544025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150258508145454250710873329544024999999 rfl
  have hInt7 : (0 : Int) * 6150258508145454250710873329544025000000 < (8208955053328637256770723593405766835761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8208955053328637256770723593405766835760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P08LogPositive.lo = N3.frac (317463665473) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082P08LogPositive.hi = N3.frac (317463669107) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082P08LogValue.lo = N3.frac (317463665473) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082P08LogValue.hi = N3.frac (317463669107) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317463665473 : Int) * 1099511627776 = (317463665473 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082P08LogPositive.lo = q11EdgeS002G000082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317463669107 : Int) * 1099511627776 = (317463669107 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082P08LogPositive.hi = q11EdgeS002G000082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P08AtanMagnitude : Rat := ((89925672855133575431 : Rat) / 11060217668750000000)
def q11EdgeS002G000082P08AtanReduced : Rat := ((11060217668750000000 : Rat) / 89925672855133575431)
def q11EdgeS002G000082P08AtanRatio : Rat := ((11060217668750000000 : Rat) / 89925672855133575431)
def q11EdgeS002G000082P08AtanDown : Rat := ((67616051937 : Rat) / 549755813888)
def q11EdgeS002G000082P08AtanUp : Rat := ((135232103875 : Rat) / 1099511627776)
def q11EdgeS002G000082P08AtanIndex : Nat := 0
theorem q11EdgeS002G000082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P08AtanArgument = q11EdgeS002G000082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P08AtanArgument = N3.frac (89925672855133575431) (11060217668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (0 : Int) * 11060217668750000000 ≤ (89925672855133575431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89925672855133575431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P08AtanMagnitude = N3.frac (89925672855133575431) (11060217668750000000) := rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89925672855133575431 : Int) * 11060217668750000000 = (89925672855133575431 : Int) * 11060217668750000000 := rfl
  have hBridge11 : q11EdgeS002G000082P08AtanArgument = q11EdgeS002G000082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P08AtanMagnitude = q11EdgeS002G000082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P08AtanMagnitude = N3.frac (89925672855133575431) (11060217668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt5 : (1 : Int) * 11060217668750000000 < (89925672855133575431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78865455186383575430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11060217668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11060217668750000000 * (89925672855133575431 : Int) = (11060217668750000000 : Int) * 1 * (89925672855133575431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P08AtanMagnitude) = N3.frac (11060217668750000000) (89925672855133575431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P08AtanReduced = N3.frac (11060217668750000000) (89925672855133575431) := rfl
  have hInt14 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11060217668750000000 : Int) * 89925672855133575431 = (11060217668750000000 : Int) * 89925672855133575431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P08AtanMagnitude) = q11EdgeS002G000082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P08AtanIndex_exact : atIdx q11EdgeS002G000082P08AtanReduced = q11EdgeS002G000082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P08AtanReduced = N3.frac (11060217668750000000) (89925672855133575431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (89925672855133575431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89925672855133575430 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11060217668750000000 : Int) * 8 < (1 : Int) * 89925672855133575431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1443931505133575430 rfl
  have hBridge13 : q11EdgeS002G000082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P08AtanIndex]
theorem q11EdgeS002G000082P08AtanRatio_exact : (q11EdgeS002G000082P08AtanReduced - (q11EdgeS002G000082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P08AtanReduced * ((q11EdgeS002G000082P08AtanIndex : Rat) / 4)) = q11EdgeS002G000082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P08AtanReduced = N3.frac (11060217668750000000) (89925672855133575431) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11060217668750000000 : Int) * 1 - (0 : Int) * 89925672855133575431) * (89925672855133575431 : Int) = (11060217668750000000 : Int) * 89925672855133575431 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P08AtanReduced - ((q11EdgeS002G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (11060217668750000000) (89925672855133575431) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11060217668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89925672855133575431 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P08AtanReduced * ((q11EdgeS002G000082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P08AtanReduced * ((q11EdgeS002G000082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11060217668750000000 : Int) * 1 * (89925672855133575431 : Int) = (11060217668750000000 : Int) * 89925672855133575431 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P08AtanReduced - ((q11EdgeS002G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P08AtanReduced * ((q11EdgeS002G000082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11060217668750000000) (89925672855133575431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P08AtanRatio = N3.frac (11060217668750000000) (89925672855133575431) := rfl
  have hInt35 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (89925672855133575431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11060217668750000000 : Int) * 89925672855133575431 = (11060217668750000000 : Int) * 89925672855133575431 := rfl
  have hBridge38 : ((q11EdgeS002G000082P08AtanReduced - ((q11EdgeS002G000082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P08AtanReduced * ((q11EdgeS002G000082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P08AtanDown_exact : rdn q11EdgeS002G000082P08AtanRatio = q11EdgeS002G000082P08AtanDown := by
  have hBridge1 : q11EdgeS002G000082P08AtanRatio = N3.frac (11060217668750000000) (89925672855133575431) := rfl
  have hInt2 : 0 < (89925672855133575431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135232103874 : Int) * 89925672855133575431 ≤ (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39422640369993680306 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 < ((135232103874 : Int)+1) * 89925672855133575431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50503032485139895124 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P08AtanRatio) = N3.frac (135232103874) 1099511627776 := root129_rdn_cert (135232103874 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135232103874 : Int) * 549755813888 = (67616051937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P08AtanRatio) = q11EdgeS002G000082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P08AtanUp_exact : rup q11EdgeS002G000082P08AtanRatio = q11EdgeS002G000082P08AtanUp := by
  have hBridge1 : q11EdgeS002G000082P08AtanRatio = N3.frac (11060217668750000000) (89925672855133575431) := rfl
  have hInt2 : 0 < (89925672855133575431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135232103875 : Int)-1) * 89925672855133575431 < (11060217668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39422640369993680305 rfl
  have hInt4 : (11060217668750000000 : Int) * 1099511627776 ≤ (135232103875 : Int) * 89925672855133575431 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50503032485139895125 rfl
  have hBridge5 : (rup q11EdgeS002G000082P08AtanRatio) = N3.frac (135232103875) 1099511627776 := root129_rup_cert (135232103875 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P08AtanUp = N3.frac (135232103875) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135232103875 : Int) * 1099511627776 = (135232103875 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P08AtanRatio) = q11EdgeS002G000082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P08AtanH0 : Rat := ((138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419 : Rat) / (55 * 2 ^ 390))
def q11EdgeS002G000082P08AtanH1 : Rat := ((454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687 : Rat) / (165 * 2 ^ 312))
def q11EdgeS002G000082P08AtanH2 : Rat := ((300433685550197660687566413851524922310967955684228152203721191306157499 : Rat) / (55 * 2 ^ 234))
def q11EdgeS002G000082P08AtanH3 : Rat := ((993106787676220489621711420431562221967191521415 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G000082P08AtanH4 : Rat := ((3283398629624306497374263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G000082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P08AtanP1 : Rat := ((4571930479547081451969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G000082P08AtanP2 : Rat := ((20902548309811606170804589441390509253976961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G000082P08AtanP3 : Rat := ((95564997717833013479429882772946628408153666388696365811554086209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G000082P08AtanP4 : Rat := ((436916525844008033867909576971640976041276100900154586896776537633179244630594718795521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G000082P08AtanP5 : Rat := ((1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G000082P08AtanP6 : Rat := ((9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G000082P08AtanH6_exact : hsum (-q11EdgeS002G000082P08AtanDown ^ 2) 6 0 = q11EdgeS002G000082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge8 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (-4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P08AtanH5_exact : hsum (-q11EdgeS002G000082P08AtanDown ^ 2) 5 1 = q11EdgeS002G000082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge8 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (-4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4571930479547081451969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH6)) = q11EdgeS002G000082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P08AtanDown ^ 2) 5 0 q11EdgeS002G000082P08AtanH6 q11EdgeS002G000082P08AtanH5 q11EdgeS002G000082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9a3a9dfdb50c642d : q11EdgeS002G000082P08AtanH4 = N3.frac (3283398629624306497374263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanH4_exact : hsum (-q11EdgeS002G000082P08AtanDown ^ 2) 4 2 = q11EdgeS002G000082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge8 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (-4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P08AtanH4 = N3.frac (3283398629624306497374263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9a3a9dfdb50c642d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4571930479547081451969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4571930479547081451969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH5) = N3.frac (-4571930479547081451969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4571930479547081451969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3283398629624306497374263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH5)) = N3.frac (3283398629624306497374263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3283398629624306497374263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3283398629624306497374263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH5)) = q11EdgeS002G000082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P08AtanDown ^ 2) 4 1 q11EdgeS002G000082P08AtanH5 q11EdgeS002G000082P08AtanH4 q11EdgeS002G000082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f6219e100ae120a4 : q11EdgeS002G000082P08AtanH3 = N3.frac (993106787676220489621711420431562221967191521415) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanH3_exact : hsum (-q11EdgeS002G000082P08AtanDown ^ 2) 3 3 = q11EdgeS002G000082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge8 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (-4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P08AtanH3 = N3.frac (993106787676220489621711420431562221967191521415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6219e100ae120a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P08AtanH4 = N3.frac (3283398629624306497374263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9a3a9dfdb50c642d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4571930479547081451969 : Int) * (3283398629624306497374263 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1667941141253609520474557437268907720894585983 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH4) = N3.frac (-1667941141253609520474557437268907720894585983) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1667941141253609520474557437268907720894585983 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (993106787676220489621711420431562221967191521415 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH4)) = N3.frac (993106787676220489621711420431562221967191521415) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (993106787676220489621711420431562221967191521415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (993106787676220489621711420431562221967191521415 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH4)) = q11EdgeS002G000082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P08AtanDown ^ 2) 3 2 q11EdgeS002G000082P08AtanH4 q11EdgeS002G000082P08AtanH3 q11EdgeS002G000082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d1390d009b15c2d : q11EdgeS002G000082P08AtanH2 = N3.frac (300433685550197660687566413851524922310967955684228152203721191306157499) (((55 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanH2_exact : hsum (-q11EdgeS002G000082P08AtanDown ^ 2) 2 4 = q11EdgeS002G000082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge8 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (-4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P08AtanH2 = N3.frac (300433685550197660687566413851524922310967955684228152203721191306157499) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d1390d009b15c2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P08AtanH3 = N3.frac (993106787676220489621711420431562221967191521415) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6219e100ae120a4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4571930479547081451969 : Int) * (993106787676220489621711420431562221967191521415 : Int) * (((11 * 2 ^ 234 : Nat) : Int) : Int) = (-648630741717429191912568817732839519376167818253771244685974908202305 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH3) = N3.frac (-648630741717429191912568817732839519376167818253771244685974908202305) (((11 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 234 : Nat) : Int) + (-648630741717429191912568817732839519376167818253771244685974908202305 : Int) * 5) * (((55 * 2 ^ 234 : Nat) : Int) : Int) = (300433685550197660687566413851524922310967955684228152203721191306157499 : Int) * 5 * ((11 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH3)) = N3.frac (300433685550197660687566413851524922310967955684228152203721191306157499) (((55 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (300433685550197660687566413851524922310967955684228152203721191306157499 : Int) * ((55 * 2 ^ 234 : Nat) : Int) = (300433685550197660687566413851524922310967955684228152203721191306157499 : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH3)) = q11EdgeS002G000082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P08AtanDown ^ 2) 2 3 q11EdgeS002G000082P08AtanH3 q11EdgeS002G000082P08AtanH2 q11EdgeS002G000082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_082304d20fc9c261 : q11EdgeS002G000082P08AtanH1 = N3.frac (454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687) (((165 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanH1_exact : hsum (-q11EdgeS002G000082P08AtanDown ^ 2) 1 5 = q11EdgeS002G000082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge8 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (-4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P08AtanH1 = N3.frac (454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_082304d20fc9c261
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P08AtanH2 = N3.frac (300433685550197660687566413851524922310967955684228152203721191306157499) (((55 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7d1390d009b15c2d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-4571930479547081451969 : Int) * (300433685550197660687566413851524922310967955684228152203721191306157499 : Int) * (((55 * 2 ^ 312 : Nat) : Int) : Int) = (-1373561924049612266283185094668415597496632120667718260779603116131489006477139085163117665531 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((55 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH2) = N3.frac (-1373561924049612266283185094668415597496632120667718260779603116131489006477139085163117665531) (((55 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 312 : Nat) : Int) + (-1373561924049612266283185094668415597496632120667718260779603116131489006477139085163117665531 : Int) * 3) * (((165 * 2 ^ 312 : Nat) : Int) : Int) = (454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687 : Int) * 3 * ((55 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH2)) = N3.frac (454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687) (((165 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687 : Int) * ((165 * 2 ^ 312 : Nat) : Int) = (454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687 : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH2)) = q11EdgeS002G000082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P08AtanDown ^ 2) 1 4 q11EdgeS002G000082P08AtanH2 q11EdgeS002G000082P08AtanH1 q11EdgeS002G000082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68c1fbc6bb2a0a9f : q11EdgeS002G000082P08AtanH0 = N3.frac (138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419) (((55 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanH0_exact : hsum (-q11EdgeS002G000082P08AtanDown ^ 2) 0 6 = q11EdgeS002G000082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge8 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (-4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P08AtanH0 = N3.frac (138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68c1fbc6bb2a0a9f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P08AtanH1 = N3.frac (454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687) (((165 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_082304d20fc9c261
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-4571930479547081451969 : Int) * (454782778976484188715705889400859465329184903363058963760970911082160552191253075913506407868687 : Int) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (-693078416258570569901291799806983940554110317227015456858692209353547073607553787639275417082984663895286603549864901 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((165 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH1) = N3.frac (-693078416258570569901291799806983940554110317227015456858692209353547073607553787639275417082984663895286603549864901) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 390 : Nat) : Int) + (-693078416258570569901291799806983940554110317227015456858692209353547073607553787639275417082984663895286603549864901 : Int) * 1) * (((55 * 2 ^ 390 : Nat) : Int) : Int) = (138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419 : Int) * 1 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH1)) = N3.frac (138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419) (((55 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419 : Int) * ((55 * 2 ^ 390 : Nat) : Int) = (138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419 : Int) * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P08AtanDown ^ 2)) * q11EdgeS002G000082P08AtanH1)) = q11EdgeS002G000082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P08AtanDown ^ 2) 0 5 q11EdgeS002G000082P08AtanH1 q11EdgeS002G000082P08AtanH0 q11EdgeS002G000082P08AtanH1_exact hBridge33
theorem q11EdgeS002G000082P08AtanP0_exact : (q11EdgeS002G000082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c9860648b79471d7 : q11EdgeS002G000082P08AtanP1 = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanP1_exact : (q11EdgeS002G000082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P08AtanP1 = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9860648b79471d7
  have hBridge2 : q11EdgeS002G000082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge10 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4571930479547081451969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P08AtanP0 * (q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4571930479547081451969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4571930479547081451969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P08AtanP0 * (q11EdgeS002G000082P08AtanDown ^ 2)) = q11EdgeS002G000082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08AtanDown ^ 2) 0 q11EdgeS002G000082P08AtanP0 q11EdgeS002G000082P08AtanP1 q11EdgeS002G000082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2d14f01040df3800 : q11EdgeS002G000082P08AtanP2 = N3.frac (20902548309811606170804589441390509253976961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanP2_exact : (q11EdgeS002G000082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P08AtanP2 = N3.frac (20902548309811606170804589441390509253976961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2d14f01040df3800
  have hBridge2 : q11EdgeS002G000082P08AtanP1 = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c9860648b79471d7
  have hBridge3 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge10 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4571930479547081451969 : Int) * (4571930479547081451969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (20902548309811606170804589441390509253976961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P08AtanP1 * (q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (20902548309811606170804589441390509253976961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20902548309811606170804589441390509253976961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (20902548309811606170804589441390509253976961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P08AtanP1 * (q11EdgeS002G000082P08AtanDown ^ 2)) = q11EdgeS002G000082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08AtanDown ^ 2) 1 q11EdgeS002G000082P08AtanP1 q11EdgeS002G000082P08AtanP2 q11EdgeS002G000082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e33736aa27fad7b2 : q11EdgeS002G000082P08AtanP3 = N3.frac (95564997717833013479429882772946628408153666388696365811554086209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanP3_exact : (q11EdgeS002G000082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P08AtanP3 = N3.frac (95564997717833013479429882772946628408153666388696365811554086209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e33736aa27fad7b2
  have hBridge2 : q11EdgeS002G000082P08AtanP2 = N3.frac (20902548309811606170804589441390509253976961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2d14f01040df3800
  have hBridge3 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge10 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20902548309811606170804589441390509253976961 : Int) * (4571930479547081451969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (95564997717833013479429882772946628408153666388696365811554086209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P08AtanP2 * (q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (95564997717833013479429882772946628408153666388696365811554086209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95564997717833013479429882772946628408153666388696365811554086209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (95564997717833013479429882772946628408153666388696365811554086209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P08AtanP2 * (q11EdgeS002G000082P08AtanDown ^ 2)) = q11EdgeS002G000082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08AtanDown ^ 2) 2 q11EdgeS002G000082P08AtanP2 q11EdgeS002G000082P08AtanP3 q11EdgeS002G000082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_93cab2f4ec1dcbee : q11EdgeS002G000082P08AtanP4 = N3.frac (436916525844008033867909576971640976041276100900154586896776537633179244630594718795521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanP4_exact : (q11EdgeS002G000082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P08AtanP4 = N3.frac (436916525844008033867909576971640976041276100900154586896776537633179244630594718795521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93cab2f4ec1dcbee
  have hBridge2 : q11EdgeS002G000082P08AtanP3 = N3.frac (95564997717833013479429882772946628408153666388696365811554086209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e33736aa27fad7b2
  have hBridge3 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge10 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95564997717833013479429882772946628408153666388696365811554086209 : Int) * (4571930479547081451969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (436916525844008033867909576971640976041276100900154586896776537633179244630594718795521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P08AtanP3 * (q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (436916525844008033867909576971640976041276100900154586896776537633179244630594718795521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (436916525844008033867909576971640976041276100900154586896776537633179244630594718795521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (436916525844008033867909576971640976041276100900154586896776537633179244630594718795521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P08AtanP3 * (q11EdgeS002G000082P08AtanDown ^ 2)) = q11EdgeS002G000082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08AtanDown ^ 2) 3 q11EdgeS002G000082P08AtanP3 q11EdgeS002G000082P08AtanP4 q11EdgeS002G000082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b79999056905e7b0 : q11EdgeS002G000082P08AtanP5 = N3.frac (1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanP5_exact : (q11EdgeS002G000082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P08AtanP5 = N3.frac (1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b79999056905e7b0
  have hBridge2 : q11EdgeS002G000082P08AtanP4 = N3.frac (436916525844008033867909576971640976041276100900154586896776537633179244630594718795521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_93cab2f4ec1dcbee
  have hBridge3 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge10 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (436916525844008033867909576971640976041276100900154586896776537633179244630594718795521 : Int) * (4571930479547081451969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P08AtanP4 * (q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P08AtanP4 * (q11EdgeS002G000082P08AtanDown ^ 2)) = q11EdgeS002G000082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08AtanDown ^ 2) 4 q11EdgeS002G000082P08AtanP4 q11EdgeS002G000082P08AtanP5 q11EdgeS002G000082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4e9e779f4fc4335a : q11EdgeS002G000082P08AtanP6 = N3.frac (9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanP6_exact : (q11EdgeS002G000082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P08AtanP6 = N3.frac (9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4e9e779f4fc4335a
  have hBridge2 : q11EdgeS002G000082P08AtanP5 = N3.frac (1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b79999056905e7b0
  have hBridge3 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (67616051937 : Int) * (67616051937 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4571930479547081451969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P08AtanDown ^ 2) = (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanDown) := pow_two q11EdgeS002G000082P08AtanDown
  have hBridge10 : (q11EdgeS002G000082P08AtanDown ^ 2) = N3.frac (4571930479547081451969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1997551981524040456909551083339598795532864878868933762601102198553266600330905362619817034383195883493830849 : Int) * (4571930479547081451969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P08AtanP5 * (q11EdgeS002G000082P08AtanDown ^ 2)) = N3.frac (9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P08AtanP5 * (q11EdgeS002G000082P08AtanDown ^ 2)) = q11EdgeS002G000082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P08AtanDown ^ 2) 5 q11EdgeS002G000082P08AtanP5 q11EdgeS002G000082P08AtanP6 q11EdgeS002G000082P08AtanP5_exact hBridge19
def q11EdgeS002G000082P08AtanSeries : QI := ⟨((36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Rat) / (715 * 2 ^ 507)), ((36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS002G000082P08AtanShifted : QI := ⟨((36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Rat) / (715 * 2 ^ 507)), ((36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Rat) / (715 * 2 ^ 507))⟩
def q11EdgeS002G000082P08AtanPositive : QI := ⟨((8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317 : Rat) / (13637542724609375 * 2 ^ 507)), ((8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819 : Rat) / (13637542724609375 * 2 ^ 507))⟩
def q11EdgeS002G000082P08AtanValue : QI := ⟨((1592552495839 : Rat) / 1099511627776), ((796276247921 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_aebddc6415edf47f : q11EdgeS002G000082P08AtanSeries.lo = N3.frac (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a92ae0adf9af81b : q11EdgeS002G000082P08AtanSeries.hi = N3.frac (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanSeries_exact : atser q11EdgeS002G000082P08AtanRatio = q11EdgeS002G000082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P08AtanRatio q11EdgeS002G000082P08AtanDown q11EdgeS002G000082P08AtanUp q11EdgeS002G000082P08AtanH0 q11EdgeS002G000082P08AtanP6 q11EdgeS002G000082P08AtanSeries
    q11EdgeS002G000082P08AtanDown_exact q11EdgeS002G000082P08AtanUp_exact q11EdgeS002G000082P08AtanH0_exact q11EdgeS002G000082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P08AtanDown = N3.frac (67616051937) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G000082P08AtanUp = N3.frac (135232103875) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P08AtanH0 = N3.frac (138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419) (((55 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68c1fbc6bb2a0a9f
  have hBridge7 : q11EdgeS002G000082P08AtanP6 = N3.frac (9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4e9e779f4fc4335a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (67616051937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67616051937 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (67616051937 : Int) * (138001983395049996257320929352698536653326571914811356814319300573591393562062627564538941800111918391744043922330127419 : Int) * (((55 * 2 ^ 429 : Nat) : Int) : Int) = (9331149276648712135646667575589172045455227650414050241914452692885469557708634058250552908215387746388870785862683089622931760603 : Int) * 549755813888 * ((55 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanH0) = N3.frac (9331149276648712135646667575589172045455227650414050241914452692885469557708634058250552908215387746388870785862683089622931760603) (((55 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (67616051937 : Int) * (9132668788809429074609587858773356226105798620463564584458031049850286616009856935923072910546302186076256667289895412525003991681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (617515007147557240704119740656983875696171994778127333958868050463435615902458462283314178956136523657028809058016097248588710212634811936097 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanP6) = N3.frac (617515007147557240704119740656983875696171994778127333958868050463435615902458462283314178956136523657028809058016097248588710212634811936097) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (617515007147557240704119740656983875696171994778127333958868050463435615902458462283314178956136523657028809058016097248588710212634811936097 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (617515007147557240704119740656983875696171994778127333958868050463435615902458462283314178956136523657028809058016097248588710212634811936097 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanP6) / (13 : Rat)) = N3.frac (617515007147557240704119740656983875696171994778127333958868050463435615902458462283314178956136523657028809058016097248588710212634811936097) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((9331149276648712135646667575589172045455227650414050241914452692885469557708634058250552908215387746388870785862683089622931760603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (617515007147557240704119740656983875696171994778127333958868050463435615902458462283314178956136523657028809058016097248588710212634811936097 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanH0) - ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanP6) / (13 : Rat))) = N3.frac (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((9331149276648712135646667575589172045455227650414050241914452692885469557708634058250552908215387746388870785862683089622931760603 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (617515007147557240704119740656983875696171994778127333958868050463435615902458462283314178956136523657028809058016097248588710212634811936097 : Int) * ((55 * 2 ^ 429 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (36662168683495708362151116975887996923186673260644319032770777738022344345100513304710626617563307671037517821759868426472325472767225925016835960073633751 : Int) * ((55 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanH0) + ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanP6) / (13 : Rat))) = N3.frac (36662168683495708362151116975887996923186673260644319032770777738022344345100513304710626617563307671037517821759868426472325472767225925016835960073633751) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((135232103875 : Int) * 549755813888 - (67616051937 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G000082P08AtanUp - q11EdgeS002G000082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((36662168683495708362151116975887996923186673260644319032770777738022344345100513304710626617563307671037517821759868426472325472767225925016835960073633751 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 507 : Nat) : Int)) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanH0) + ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P08AtanUp - q11EdgeS002G000082P08AtanDown)) = N3.frac (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P08AtanSeries.lo = N3.frac (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aebddc6415edf47f
  have hBridge52 : q11EdgeS002G000082P08AtanSeries.hi = N3.frac (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a92ae0adf9af81b
  have hInt53 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanH0) - ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanP6) / (13 : Rat))) = q11EdgeS002G000082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanH0) + ((q11EdgeS002G000082P08AtanDown * q11EdgeS002G000082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P08AtanUp - q11EdgeS002G000082P08AtanDown)) = q11EdgeS002G000082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0c15d0e7a6cc1f8b : q11EdgeS002G000082P08AtanShifted.lo = N3.frac (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9a5594b6340acdf : q11EdgeS002G000082P08AtanShifted.hi = N3.frac (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271) (((715 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanShifted_exact : atanS q11EdgeS002G000082P08AtanReduced = q11EdgeS002G000082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P08AtanReduced q11EdgeS002G000082P08AtanRatio q11EdgeS002G000082P08AtanIndex q11EdgeS002G000082P08AtanSeries q11EdgeS002G000082P08AtanShifted
    q11EdgeS002G000082P08AtanIndex_exact q11EdgeS002G000082P08AtanRatio_exact q11EdgeS002G000082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P08AtanSeries.lo = N3.frac (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aebddc6415edf47f
  have hBridge5 : q11EdgeS002G000082P08AtanSeries.hi = N3.frac (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a92ae0adf9af81b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P08AtanSeries.lo) = N3.frac (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 507 : Nat) : Int) + (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Int) * 1) * (((715 * 2 ^ 507 : Nat) : Int) : Int) = (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Int) * 1 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P08AtanSeries.hi) = N3.frac (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271) (((715 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P08AtanShifted.lo = N3.frac (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c15d0e7a6cc1f8b
  have hBridge17 : q11EdgeS002G000082P08AtanShifted.hi = N3.frac (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9a5594b6340acdf
  have hInt18 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P08AtanSeries.lo) = q11EdgeS002G000082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) = (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Int) * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P08AtanSeries.hi) = q11EdgeS002G000082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_103ad1760085b409 : q11EdgeS002G000082P08AtanPositive.lo = N3.frac (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b599e930313ac65 : q11EdgeS002G000082P08AtanPositive.hi = N3.frac (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G000082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P08AtanPositive_exact : atanP q11EdgeS002G000082P08AtanMagnitude = q11EdgeS002G000082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P08AtanMagnitude q11EdgeS002G000082P08AtanReduced q11EdgeS002G000082P08AtanShifted q11EdgeS002G000082P08AtanPositive
    q11EdgeS002G000082P08AtanReduced_exact q11EdgeS002G000082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P08AtanMagnitude = N3.frac (89925672855133575431) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (1 : Int) * 11060217668750000000 < (89925672855133575431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78865455186383575430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P08AtanShifted.lo = N3.frac (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0c15d0e7a6cc1f8b
  have hBridge24 : q11EdgeS002G000082P08AtanShifted.hi = N3.frac (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271) (((715 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9a5594b6340acdf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (36662168683768175429225816004872108497808513337378968406794881055022380627587346897637400594417069739359099457426283985035778321323164072308180091420557271 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317 : Int) * 100000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P08AtanShifted.hi) = N3.frac (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 507 : Nat) : Int) - (36662168683427781711364885679410543751714405034317740113345183731286868859549535386961356186712143111352342804157595257475943702069881166893446130760663081 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) = (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819 : Int) * 200000000000000000000 * ((715 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P08AtanShifted.lo) = N3.frac (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P08AtanPositive.lo = N3.frac (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_103ad1760085b409
  have hBridge46 : q11EdgeS002G000082P08AtanPositive.hi = N3.frac (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b599e930313ac65
  have hInt47 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P08AtanShifted.hi) = q11EdgeS002G000082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) = (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P08AtanShifted.lo) = q11EdgeS002G000082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P08AtanValue_exact : atanI q11EdgeS002G000082P08AtanArgument = q11EdgeS002G000082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P08AtanArgument q11EdgeS002G000082P08AtanMagnitude q11EdgeS002G000082P08AtanPositive q11EdgeS002G000082P08AtanValue
    q11EdgeS002G000082P08AtanMagnitude_exact q11EdgeS002G000082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P08AtanArgument = N3.frac (89925672855133575431) (11060217668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11060217668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11060217668749999999 rfl
  have hInt7 : (0 : Int) * 11060217668750000000 ≤ (89925672855133575431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89925672855133575431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P08AtanPositive.lo = N3.frac (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_103ad1760085b409
  have hBridge10 : q11EdgeS002G000082P08AtanPositive.hi = N3.frac (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819) (((13637542724609375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b599e930313ac65
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1592552495839 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) ≤ (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5379023461186286074959253313588076136052865763920397193163652354760001800913076973856706682162988300263582574509440118944771679412473854790583689878041678447639099604992 rfl
  have hInt13 : (8276331094818127652826513089183252482795030400587412208820005105540726670104258480007795114549782288664355526715050370288376387806573821042281100068208004309839126725317 : Int) * 1099511627776 < ((1592552495839 : Int)+1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 335025085312106105361622255825335469989368276413566001368948544138278629822622017211501608884427403747364640215182563603056295270895422634049848272358321552360900395007 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P08AtanPositive.lo) = N3.frac (1592552495839) 1099511627776 := root129_rdn_cert (1592552495839 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1592552495842 : Int)-1) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) < (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1089500061597673346098886534525945140379463426123603156219975863992830581047603416019987072357247097065875212431925589139139652986807067686204179132380431907781601132543 rfl
  have hInt17 : (8276331094824620147778883425098528805461430240147530648790098503139085171838140728709211802189776065068189698916531664345689932383410490847970945673205474132936415509819 : Int) * 1099511627776 ≤ (1592552495842 : Int) * ((13637542724609375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4624548484900718834221989034887466465662770614210360038312625034905449849688095575048221218690168606945072002292697093408688321696562209738429359018019568092218398867456 rfl
  have hBridge18 : (rup q11EdgeS002G000082P08AtanPositive.hi) = N3.frac (1592552495842) 1099511627776 := root129_rup_cert (1592552495842 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P08AtanValue.lo = N3.frac (1592552495839) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082P08AtanValue.hi = N3.frac (796276247921) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1592552495839 : Int) * 1099511627776 = (1592552495839 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P08AtanPositive.lo) = q11EdgeS002G000082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1592552495842 : Int) * 549755813888 = (796276247921 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P08AtanPositive.hi) = q11EdgeS002G000082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P08 : EV := ⟨⟨((-854159877843 : Rat) / 1099511627776), ((-427079937879 : Rat) / 549755813888)⟩, ⟨((317463665473 : Rat) / 2199023255552), ((317463669107 : Rat) / 2199023255552)⟩, ⟨((1592552495839 : Rat) / 1099511627776), ((796276247921 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G000082P08AtU_exact : edge q11EdgeS002G000082P08U q11EdgeS002G000082Y = q11EdgeS002G000082P08 := by
  refine q11Edge082_exact q11EdgeS002G000082P08U q11EdgeS002G000082Y q11EdgeS002G000082P08LogArgument q11EdgeS002G000082P08AtanArgument q11EdgeS002G000082P08LogValue q11EdgeS002G000082P08AtanValue q11EdgeS002G000082P08
    q11EdgeS002G000082P08LogArgument_exact q11EdgeS002G000082P08AtanArgument_exact q11EdgeS002G000082P08LogValue_exact q11EdgeS002G000082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P08U = N3.frac (89925672855133575431) (78423583877207845000) := rfl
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
  have hInt18 : (0 : Int) * 78423583877207845000 ≤ (89925672855133575431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89925672855133575431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P08LogValue.lo = N3.frac (317463665473) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082P08LogValue.hi = N3.frac (317463669107) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317463665473 : Int) * (2199023255552 : Int) = (317463665473 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.lo) = N3.frac (317463665473) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317463669107 : Int) * (2199023255552 : Int) = (317463669107 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.hi) = N3.frac (317463669107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P08AtanValue.lo = N3.frac (1592552495839) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082P08AtanValue.hi = N3.frac (796276247921) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317463665473 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881559590079 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1881559590079) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89925672855133575431 : Int) * (-1881559590079 : Int) * (172455284729712933923654205440000 : Int) = (-169200512154883387738741985749049 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.lo) - (1 : Rat))) = N3.frac (-169200512154883387738741985749049) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1592552495839 : Int) * (1077845529560705837022838784 : Int) = (220174715661130233191640625 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P08AtanValue.lo) = N3.frac (220174715661130233191640625) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172455284729712933923654205440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169200512154883387738741985749049 : Int) * 1077845529560705837022838784 + (220174715661130233191640625 : Int) * 172455284729712933923654205440000) * (172455284729712933923654205440000 : Int) = (-133972557649102550428079485749049 : Int) * 172455284729712933923654205440000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P08AtanValue.lo)) = N3.frac (-133972557649102550428079485749049) (172455284729712933923654205440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317463669107 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881559586445 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881559586445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34491056945942586784730841088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89925672855133575431 : Int) * (-1881559586445 : Int) * (34491056945942586784730841088000 : Int) = (-33840102365618698516637314526559 : Int) * 78423583877207845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.hi) - (1 : Rat))) = N3.frac (-33840102365618698516637314526559) (34491056945942586784730841088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (796276247921 : Int) * (538922764780352918511419392 : Int) = (110087357830772495677109375 : Int) * 15684716775441569 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P08AtanValue.hi) = N3.frac (110087357830772495677109375) (538922764780352918511419392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34491056945942586784730841088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538922764780352918511419392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34491056945942586784730841088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-33840102365618698516637314526559 : Int) * 538922764780352918511419392 + (110087357830772495677109375 : Int) * 34491056945942586784730841088000) * (34491056945942586784730841088000 : Int) = (-26794511464449258793302314526559 : Int) * 34491056945942586784730841088000 * 538922764780352918511419392 := rfl
  have hBridge77 : ((q11EdgeS002G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P08AtanValue.hi)) = N3.frac (-26794511464449258793302314526559) (34491056945942586784730841088000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172455284729712933923654205440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-854159877843 : Int) * 172455284729712933923654205440000 ≤ (-133972557649102550428079485749049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32637865954805813353765431934976 rfl
  have hInt80 : (-133972557649102550428079485749049 : Int) * 1099511627776 < ((-854159877843 : Int)+1) * 172455284729712933923654205440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139817418774907120569888773505023 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P08AtanValue.lo))) = N3.frac (-854159877843) 1099511627776 := root129_rdn_cert (-854159877843 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34491056945942586784730841088000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-854159875758 : Int)-1) * 34491056945942586784730841088000 < (-26794511464449258793302314526559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3615816012261130416435511689215 rfl
  have hInt84 : (-26794511464449258793302314526559 : Int) * 1099511627776 ≤ (-854159875758 : Int) * 34491056945942586784730841088000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30875240933681456368295329398784 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P08AtanValue.hi))) = N3.frac (-854159875758) 1099511627776 := root129_rup_cert (-854159875758 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P08.g.lo = N3.frac (-854159877843) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-854159877843 : Int) * 1099511627776 = (-854159877843 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P08AtanValue.lo))) = q11EdgeS002G000082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P08.g.hi = N3.frac (-427079937879) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-854159875758 : Int) * 549755813888 = (-427079937879 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P08AtanValue.hi))) = q11EdgeS002G000082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P08.l.lo = N3.frac (317463665473) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317463665473 : Int) * 2199023255552 = (317463665473 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.lo) = q11EdgeS002G000082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P08.l.hi = N3.frac (317463669107) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317463669107 : Int) * 2199023255552 = (317463669107 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P08LogValue.hi) = q11EdgeS002G000082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P08.a.lo = N3.frac (1592552495839) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1592552495839 : Int) * 1099511627776 = (1592552495839 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082P08AtanValue.lo = q11EdgeS002G000082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P08.a.hi = N3.frac (796276247921) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (796276247921 : Int) * 549755813888 = (796276247921 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G000082P08AtanValue.hi = q11EdgeS002G000082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P08_exact : edge (q11EdgeS002G000082X - pinnedEdge 8) q11EdgeS002G000082Y = q11EdgeS002G000082P08 := by
  rw [q11EdgeS002G000082P08U_exact]
  exact q11EdgeS002G000082P08AtU_exact

end Li2Lean.P0.Q11Data
end
