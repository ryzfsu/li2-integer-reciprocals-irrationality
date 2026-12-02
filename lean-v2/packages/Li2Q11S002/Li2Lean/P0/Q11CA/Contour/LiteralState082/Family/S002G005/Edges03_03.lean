/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082P03U : Rat := ((88902836212091711991 : Rat) / 50215639561285201250)
def q11EdgeS002G005082P03LogArgument : Rat := ((7960256057720791614929357247273293184081 : Rat) / 2521610456548911399065774642253001562500)
def q11EdgeS002G005082P03AtanArgument : Rat := ((29634278737363903997 : Rat) / 2506475417500000000)
theorem q11EdgeS002G005082P03U_exact : q11EdgeS002G005082X - pinnedEdge 3 = q11EdgeS002G005082P03U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50215639561285201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (20 : Int) * 200862558245140805000) * (50215639561285201250 : Int) = (88902836212091711991 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 3) = N3.frac (88902836212091711991) (50215639561285201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P03U = N3.frac (88902836212091711991) (50215639561285201250) := rfl
  have hInt9 : (50215639561285201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50215639561285201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (88902836212091711991 : Int) * 50215639561285201250 = (88902836212091711991 : Int) * 50215639561285201250 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 3) = q11EdgeS002G005082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P03LogArgument_exact : q11EdgeS002G005082P03U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P03LogArgument := by
  have hBridge1 : q11EdgeS002G005082P03U = N3.frac (88902836212091711991) (50215639561285201250) := rfl
  have hInt2 : (50215639561285201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50215639561285201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2521610456548911399065774642253001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88902836212091711991 : Int) * (88902836212091711991 : Int) * (2521610456548911399065774642253001562500 : Int) = (7903714286554005421173107247273293184081 : Int) * 50215639561285201250 * 50215639561285201250 := rfl
  have hBridge6 : (q11EdgeS002G005082P03U * q11EdgeS002G005082P03U) = N3.frac (7903714286554005421173107247273293184081) (2521610456548911399065774642253001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03U ^ 2) = (q11EdgeS002G005082P03U * q11EdgeS002G005082P03U) := pow_two q11EdgeS002G005082P03U
  have hBridge8 : (q11EdgeS002G005082P03U ^ 2) = N3.frac (7903714286554005421173107247273293184081) (2521610456548911399065774642253001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (2521610456548911399065774642253001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2521610456548911399065774642253001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7903714286554005421173107247273293184081 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 2521610456548911399065774642253001562500) * (2521610456548911399065774642253001562500 : Int) = (7960256057720791614929357247273293184081 : Int) * 2521610456548911399065774642253001562500 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P03U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (7960256057720791614929357247273293184081) (2521610456548911399065774642253001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P03LogArgument = N3.frac (7960256057720791614929357247273293184081) (2521610456548911399065774642253001562500) := rfl
  have hInt23 : (2521610456548911399065774642253001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2521610456548911399065774642253001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7960256057720791614929357247273293184081 : Int) * 2521610456548911399065774642253001562500 = (7960256057720791614929357247273293184081 : Int) * 2521610456548911399065774642253001562500 := rfl
  have hBridge26 : ((q11EdgeS002G005082P03U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P03AtanArgument_exact : q11EdgeS002G005082P03U / q11EdgeS002G005082Y = q11EdgeS002G005082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P03U = N3.frac (88902836212091711991) (50215639561285201250) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (50215639561285201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2506475417500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88902836212091711991 : Int) * 40172511649028161 * (2506475417500000000 : Int) = (29634278737363903997 : Int) * 50215639561285201250 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P03U / q11EdgeS002G005082Y) = N3.frac (29634278737363903997) (2506475417500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P03AtanArgument = N3.frac (29634278737363903997) (2506475417500000000) := rfl
  have hInt10 : (2506475417500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2506475417500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29634278737363903997 : Int) * 2506475417500000000 = (29634278737363903997 : Int) * 2506475417500000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P03U / q11EdgeS002G005082Y) = q11EdgeS002G005082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P03LogK : Int := 2
def q11EdgeS002G005082P03LogDown : Rat := ((433869259663 : Rat) / 549755813888)
def q11EdgeS002G005082P03LogUp : Rat := ((867738519327 : Rat) / 1099511627776)
def q11EdgeS002G005082P03LogY : Rat := ((-115886554225 : Rat) / 983625073551)
theorem q11EdgeS002G005082P03LogK_exact : logRed q11EdgeS002G005082P03LogArgument = q11EdgeS002G005082P03LogK := by
  have hBridge1 : q11EdgeS002G005082P03LogArgument = N3.frac (7960256057720791614929357247273293184081) (2521610456548911399065774642253001562500) := rfl
  have hInt2 : (2521610456548911399065774642253001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1122212760088608483108584200968430889679 : Int) * 7960256057720791614929357247273293184081 + (3542617337403018780541068859654689890272 : Int) * 2521610456548911399065774642253001562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P03LogArgument.num = (7960256057720791614929357247273293184081 : Int) ∧ q11EdgeS002G005082P03LogArgument.den = (2521610456548911399065774642253001562500 : Nat) := N3.canonical hInt2 (-1122212760088608483108584200968430889679) (3542617337403018780541068859654689890272) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7960256057720791614929357247273293184081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7960256057720791614929357247273293184081 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7960256057720791614929357247273293184081 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2521610456548911399065774642253001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2521610456548911399065774642253001562500 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2521610456548911399065774642253001562500 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2521610456548911399065774642253001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7960256057720791614929357247273293184081 : Int) * 1 * (10086441826195645596263098569012006250000 : Int) = (7960256057720791614929357247273293184081 : Int) * 2521610456548911399065774642253001562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P03LogArgument / pow2z (2 : Int)) = N3.frac (7960256057720791614929357247273293184081) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (10086441826195645596263098569012006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10086441826195645596263098569012006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7960256057720791614929357247273293184081 : Int) * 3 ≤ (4 : Int) * 10086441826195645596263098569012006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16464999131620207540264322534228145447757 rfl
  have hBridge42 : (q11EdgeS002G005082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (10086441826195645596263098569012006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10086441826195645596263098569012006249999 rfl
  have hInt45 : (2 : Int) * 10086441826195645596263098569012006250000 ≤ (7960256057720791614929357247273293184081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3707884520771083652261874603795867052243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7960256057720791614929357247273293184081 : Int) - (Nat.log2 2521610456548911399065774642253001562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G005082P03LogDown_exact : rdn (q11EdgeS002G005082P03LogArgument / pow2z q11EdgeS002G005082P03LogK) = q11EdgeS002G005082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogArgument = N3.frac (7960256057720791614929357247273293184081) (2521610456548911399065774642253001562500) := rfl
  have hInt10 : (2521610456548911399065774642253001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7960256057720791614929357247273293184081 : Int) * 1 * (10086441826195645596263098569012006250000 : Int) = (7960256057720791614929357247273293184081 : Int) * 2521610456548911399065774642253001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P03LogArgument / pow2z q11EdgeS002G005082P03LogK) = N3.frac (7960256057720791614929357247273293184081) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10086441826195645596263098569012006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (867738519326 : Int) * 10086441826195645596263098569012006250000 ≤ (7960256057720791614929357247273293184081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7507251760275819191613396269328533133856 rfl
  have hInt18 : (7960256057720791614929357247273293184081 : Int) * 1099511627776 < ((867738519326 : Int)+1) * 10086441826195645596263098569012006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2579190065919826404649702299683473116143 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P03LogArgument / pow2z q11EdgeS002G005082P03LogK)) = N3.frac (867738519326) 1099511627776 := root129_rdn_cert (867738519326 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P03LogDown = N3.frac (433869259663) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867738519326 : Int) * 549755813888 = (433869259663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P03LogArgument / pow2z q11EdgeS002G005082P03LogK)) = q11EdgeS002G005082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P03LogUp_exact : rup (q11EdgeS002G005082P03LogArgument / pow2z q11EdgeS002G005082P03LogK) = q11EdgeS002G005082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogArgument = N3.frac (7960256057720791614929357247273293184081) (2521610456548911399065774642253001562500) := rfl
  have hInt10 : (2521610456548911399065774642253001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7960256057720791614929357247273293184081 : Int) * 1 * (10086441826195645596263098569012006250000 : Int) = (7960256057720791614929357247273293184081 : Int) * 2521610456548911399065774642253001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P03LogArgument / pow2z q11EdgeS002G005082P03LogK) = N3.frac (7960256057720791614929357247273293184081) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (10086441826195645596263098569012006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((867738519327 : Int)-1) * 10086441826195645596263098569012006250000 < (7960256057720791614929357247273293184081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7507251760275819191613396269328533133855 rfl
  have hInt18 : (7960256057720791614929357247273293184081 : Int) * 1099511627776 ≤ (867738519327 : Int) * 10086441826195645596263098569012006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2579190065919826404649702299683473116144 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P03LogArgument / pow2z q11EdgeS002G005082P03LogK)) = N3.frac (867738519327) 1099511627776 := root129_rup_cert (867738519327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P03LogUp = N3.frac (867738519327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (867738519327 : Int) * 1099511627776 = (867738519327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P03LogArgument / pow2z q11EdgeS002G005082P03LogK)) = q11EdgeS002G005082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P03LogY_exact : logCoordinate q11EdgeS002G005082P03LogDown = q11EdgeS002G005082P03LogY := by
  have hBridge1 : q11EdgeS002G005082P03LogDown = N3.frac (433869259663) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((433869259663 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115886554225 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P03LogDown - (1 : Rat)) = N3.frac (-115886554225) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((433869259663 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983625073551 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P03LogDown + (1 : Rat)) = N3.frac (983625073551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115886554225 : Int) * 549755813888 * (983625073551 : Int) = (-115886554225 : Int) * 549755813888 * (983625073551 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P03LogDown - (1 : Rat)) / (q11EdgeS002G005082P03LogDown + (1 : Rat))) = N3.frac (-115886554225) (983625073551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P03LogDown = ((q11EdgeS002G005082P03LogDown - (1 : Rat)) / (q11EdgeS002G005082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P03LogDown = N3.frac (-115886554225) (983625073551) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt23 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115886554225 : Int) * 983625073551 = (-115886554225 : Int) * 983625073551 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P03LogDown = q11EdgeS002G005082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P03LogH0 : Rat := ((65585561336667247451314639816337002105916526196089338032326293320896657253416164212275398708018015256758485397760844295452 : Rat) / 65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077)
def q11EdgeS002G005082P03LogH1 : Rat := ((22680055848524973221742350036394329917976145355973243723504927529446061907547278671853021228682959 : Rat) / 67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877)
def q11EdgeS002G005082P03LogH2 : Rat := ((70436782103929736363746499431555856317127840409503323964551289472776339552 : Rat) / 348689021875289045866550491425861676828326458386135281708670039088555588385)
def q11EdgeS002G005082P03LogH3 : Rat := ((10409436841828126821928450879530722778192898318711 : Rat) / 72079055696731893129495381643085617303336513758477)
def q11EdgeS002G005082P03LogH4 : Rat := ((1195952042172400727266804 : Rat) / 10642701138500311757245611)
def q11EdgeS002G005082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P03LogP1 : Rat := ((13429693450143865350625 : Rat) / 967518285318210159749601)
def q11EdgeS002G005082P03LogP2 : Rat := ((180356666164837037613961729051610454187890625 : Rat) / 936091632425089521162277683676436588355019659201)
def q11EdgeS002G005082P03LogP3 : Rat := ((2422134738283695659376985815657406546103980982591562634394775390625 : Rat) / 905685771104646872380650627080160199554094697106844887554987114515728801)
def q11EdgeS002G005082P03LogP4 : Rat := ((32528527030094473101912713976034240769624960828467892188165126957261606952490386962890625 : Rat) / 876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401)
def q11EdgeS002G005082P03LogP5 : Rat := ((436848146398887426244457688655351804193862799289909590094046796807559707291438691457568586866264438629150390625 : Rat) / 847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001)
def q11EdgeS002G005082P03LogP6 : Rat := ((5866736690400626867274108790823480164569381037915439890271191995283395580643629143684385000370861854485328883488855421543121337890625 : Rat) / 820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601)
theorem q11EdgeS002G005082P03LogH6_exact : hsum (q11EdgeS002G005082P03LogY ^ 2) 6 0 = q11EdgeS002G005082P03LogH6 := by
  have hBridge1 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt2 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge6 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge8 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P03LogH5_exact : hsum (q11EdgeS002G005082P03LogY ^ 2) 5 1 = q11EdgeS002G005082P03LogH5 := by
  have hBridge1 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt2 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge6 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge8 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13429693450143865350625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 967518285318210159749601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH6)) = q11EdgeS002G005082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 5 0 q11EdgeS002G005082P03LogH6 q11EdgeS002G005082P03LogH5 q11EdgeS002G005082P03LogH6_exact hBridge32
theorem q11EdgeS002G005082P03LogH4_exact : hsum (q11EdgeS002G005082P03LogY ^ 2) 4 2 = q11EdgeS002G005082P03LogH4 := by
  have hBridge1 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt2 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge6 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge8 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogH4 = N3.frac (1195952042172400727266804) (10642701138500311757245611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10642701138500311757245611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13429693450143865350625 : Int) * (1 : Int) * (10642701138500311757245611 : Int) = (13429693450143865350625 : Int) * 967518285318210159749601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH5) = N3.frac (13429693450143865350625) (10642701138500311757245611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10642701138500311757245611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10642701138500311757245611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10642701138500311757245611 + (13429693450143865350625 : Int) * 9) * (10642701138500311757245611 : Int) = (1195952042172400727266804 : Int) * 9 * 10642701138500311757245611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH5)) = N3.frac (1195952042172400727266804) (10642701138500311757245611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10642701138500311757245611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10642701138500311757245611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1195952042172400727266804 : Int) * 10642701138500311757245611 = (1195952042172400727266804 : Int) * 10642701138500311757245611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH5)) = q11EdgeS002G005082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 4 1 q11EdgeS002G005082P03LogH5 q11EdgeS002G005082P03LogH4 q11EdgeS002G005082P03LogH5_exact hBridge32
theorem q11EdgeS002G005082P03LogH3_exact : hsum (q11EdgeS002G005082P03LogY ^ 2) 3 3 = q11EdgeS002G005082P03LogH3 := by
  have hBridge1 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt2 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge6 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge8 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogH3 = N3.frac (10409436841828126821928450879530722778192898318711) (72079055696731893129495381643085617303336513758477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P03LogH4 = N3.frac (1195952042172400727266804) (10642701138500311757245611) := rfl
  have hInt19 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10642701138500311757245611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10297007956675984732785054520440802471905216251211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13429693450143865350625 : Int) * (1195952042172400727266804 : Int) * (10297007956675984732785054520440802471905216251211 : Int) = (16061269307448869877628051298560043755383152500 : Int) * 967518285318210159749601 * 10642701138500311757245611 := rfl
  have hBridge23 : ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH4) = N3.frac (16061269307448869877628051298560043755383152500) (10297007956675984732785054520440802471905216251211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10297007956675984732785054520440802471905216251211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72079055696731893129495381643085617303336513758477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10297007956675984732785054520440802471905216251211 + (16061269307448869877628051298560043755383152500 : Int) * 7) * (72079055696731893129495381643085617303336513758477 : Int) = (10409436841828126821928450879530722778192898318711 : Int) * 7 * 10297007956675984732785054520440802471905216251211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH4)) = N3.frac (10409436841828126821928450879530722778192898318711) (72079055696731893129495381643085617303336513758477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72079055696731893129495381643085617303336513758477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72079055696731893129495381643085617303336513758477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10409436841828126821928450879530722778192898318711 : Int) * 72079055696731893129495381643085617303336513758477 = (10409436841828126821928450879530722778192898318711 : Int) * 72079055696731893129495381643085617303336513758477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH4)) = q11EdgeS002G005082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 3 2 q11EdgeS002G005082P03LogH4 q11EdgeS002G005082P03LogH3 q11EdgeS002G005082P03LogH4_exact hBridge32
theorem q11EdgeS002G005082P03LogH2_exact : hsum (q11EdgeS002G005082P03LogY ^ 2) 2 4 = q11EdgeS002G005082P03LogH2 := by
  have hBridge1 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt2 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge6 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge8 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogH2 = N3.frac (70436782103929736363746499431555856317127840409503323964551289472776339552) (348689021875289045866550491425861676828326458386135281708670039088555588385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P03LogH3 = N3.frac (10409436841828126821928450879530722778192898318711) (72079055696731893129495381643085617303336513758477) := rfl
  have hInt19 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72079055696731893129495381643085617303336513758477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69737804375057809173310098285172335365665291677227056341734007817711117677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13429693450143865350625 : Int) * (10409436841828126821928450879530722778192898318711 : Int) * (69737804375057809173310098285172335365665291677227056341734007817711117677 : Int) = (139795545774385438087280229276704190292509746455253524563456331013044375 : Int) * 967518285318210159749601 * 72079055696731893129495381643085617303336513758477 := rfl
  have hBridge23 : ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH3) = N3.frac (139795545774385438087280229276704190292509746455253524563456331013044375) (69737804375057809173310098285172335365665291677227056341734007817711117677) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69737804375057809173310098285172335365665291677227056341734007817711117677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348689021875289045866550491425861676828326458386135281708670039088555588385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69737804375057809173310098285172335365665291677227056341734007817711117677 + (139795545774385438087280229276704190292509746455253524563456331013044375 : Int) * 5) * (348689021875289045866550491425861676828326458386135281708670039088555588385 : Int) = (70436782103929736363746499431555856317127840409503323964551289472776339552 : Int) * 5 * 69737804375057809173310098285172335365665291677227056341734007817711117677 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH3)) = N3.frac (70436782103929736363746499431555856317127840409503323964551289472776339552) (348689021875289045866550491425861676828326458386135281708670039088555588385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348689021875289045866550491425861676828326458386135281708670039088555588385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348689021875289045866550491425861676828326458386135281708670039088555588385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70436782103929736363746499431555856317127840409503323964551289472776339552 : Int) * 348689021875289045866550491425861676828326458386135281708670039088555588385 = (70436782103929736363746499431555856317127840409503323964551289472776339552 : Int) * 348689021875289045866550491425861676828326458386135281708670039088555588385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH3)) = q11EdgeS002G005082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 2 3 q11EdgeS002G005082P03LogH3 q11EdgeS002G005082P03LogH2 q11EdgeS002G005082P03LogH3_exact hBridge32
theorem q11EdgeS002G005082P03LogH1_exact : hsum (q11EdgeS002G005082P03LogY ^ 2) 1 5 = q11EdgeS002G005082P03LogH1 := by
  have hBridge1 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt2 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge6 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge8 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogH1 = N3.frac (22680055848524973221742350036394329917976145355973243723504927529446061907547278671853021228682959) (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P03LogH2 = N3.frac (70436782103929736363746499431555856317127840409503323964551289472776339552) (348689021875289045866550491425861676828326458386135281708670039088555588385) := rfl
  have hInt19 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (348689021875289045866550491425861676828326458386135281708670039088555588385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13429693450143865350625 : Int) * (70436782103929736363746499431555856317127840409503323964551289472776339552 : Int) * (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 : Int) = (189188878254071162411742351517745721914122005523697565110684944741172299385453434776370507084000 : Int) * 967518285318210159749601 * 348689021875289045866550491425861676828326458386135281708670039088555588385 := rfl
  have hBridge23 : ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH2) = N3.frac (189188878254071162411742351517745721914122005523697565110684944741172299385453434776370507084000) (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 + (189188878254071162411742351517745721914122005523697565110684944741172299385453434776370507084000 : Int) * 3) * (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 : Int) = (22680055848524973221742350036394329917976145355973243723504927529446061907547278671853021228682959 : Int) * 3 * 67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH2)) = N3.frac (22680055848524973221742350036394329917976145355973243723504927529446061907547278671853021228682959) (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22680055848524973221742350036394329917976145355973243723504927529446061907547278671853021228682959 : Int) * 67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 = (22680055848524973221742350036394329917976145355973243723504927529446061907547278671853021228682959 : Int) * 67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH2)) = q11EdgeS002G005082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 1 4 q11EdgeS002G005082P03LogH2 q11EdgeS002G005082P03LogH1 q11EdgeS002G005082P03LogH2_exact hBridge32
theorem q11EdgeS002G005082P03LogH0_exact : hsum (q11EdgeS002G005082P03LogY ^ 2) 0 6 = q11EdgeS002G005082P03LogH0 := by
  have hBridge1 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt2 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge6 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge8 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P03LogH0 = N3.frac (65585561336667247451314639816337002105916526196089338032326293320896657253416164212275398708018015256758485397760844295452) (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P03LogH1 = N3.frac (22680055848524973221742350036394329917976145355973243723504927529446061907547278671853021228682959) (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877) := rfl
  have hInt19 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13429693450143865350625 : Int) * (22680055848524973221742350036394329917976145355973243723504927529446061907547278671853021228682959 : Int) * (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 : Int) = (304586197477832899224301263032986893177980628327773355250830792431327076681021166653063964137445205826448592203497499375 : Int) * 967518285318210159749601 * 67472600910812706177991823054629752588186070051348638475182727754114668824485475711229952164796877 := rfl
  have hBridge23 : ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH1) = N3.frac (304586197477832899224301263032986893177980628327773355250830792431327076681021166653063964137445205826448592203497499375) (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 + (304586197477832899224301263032986893177980628327773355250830792431327076681021166653063964137445205826448592203497499375 : Int) * 1) * (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 : Int) = (65585561336667247451314639816337002105916526196089338032326293320896657253416164212275398708018015256758485397760844295452 : Int) * 1 * 65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH1)) = N3.frac (65585561336667247451314639816337002105916526196089338032326293320896657253416164212275398708018015256758485397760844295452) (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65585561336667247451314639816337002105916526196089338032326293320896657253416164212275398708018015256758485397760844295452 : Int) * 65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 = (65585561336667247451314639816337002105916526196089338032326293320896657253416164212275398708018015256758485397760844295452 : Int) * 65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P03LogY ^ 2) * q11EdgeS002G005082P03LogH1)) = q11EdgeS002G005082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 0 5 q11EdgeS002G005082P03LogH1 q11EdgeS002G005082P03LogH0 q11EdgeS002G005082P03LogH1_exact hBridge32
theorem q11EdgeS002G005082P03LogP0_exact : (q11EdgeS002G005082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P03LogP0 := by
  have hBridge1 : q11EdgeS002G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P03LogP1_exact : (q11EdgeS002G005082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P03LogP1 := by
  have hBridge1 : q11EdgeS002G005082P03LogP1 = N3.frac (13429693450143865350625) (967518285318210159749601) := rfl
  have hBridge2 : q11EdgeS002G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt4 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge8 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge10 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13429693450143865350625 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 1 * 967518285318210159749601 := rfl
  have hBridge15 : (q11EdgeS002G005082P03LogP0 * (q11EdgeS002G005082P03LogY ^ 2)) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13429693450143865350625 : Int) * 967518285318210159749601 = (13429693450143865350625 : Int) * 967518285318210159749601 := rfl
  have hBridge19 : (q11EdgeS002G005082P03LogP0 * (q11EdgeS002G005082P03LogY ^ 2)) = q11EdgeS002G005082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 0 q11EdgeS002G005082P03LogP0 q11EdgeS002G005082P03LogP1 q11EdgeS002G005082P03LogP0_exact hBridge19
theorem q11EdgeS002G005082P03LogP2_exact : (q11EdgeS002G005082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P03LogP2 := by
  have hBridge1 : q11EdgeS002G005082P03LogP2 = N3.frac (180356666164837037613961729051610454187890625) (936091632425089521162277683676436588355019659201) := rfl
  have hBridge2 : q11EdgeS002G005082P03LogP1 = N3.frac (13429693450143865350625) (967518285318210159749601) := rfl
  have hBridge3 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt4 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge8 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge10 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge9.trans hBridge8
  have hInt11 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (936091632425089521162277683676436588355019659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13429693450143865350625 : Int) * (13429693450143865350625 : Int) * (936091632425089521162277683676436588355019659201 : Int) = (180356666164837037613961729051610454187890625 : Int) * 967518285318210159749601 * 967518285318210159749601 := rfl
  have hBridge15 : (q11EdgeS002G005082P03LogP1 * (q11EdgeS002G005082P03LogY ^ 2)) = N3.frac (180356666164837037613961729051610454187890625) (936091632425089521162277683676436588355019659201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (936091632425089521162277683676436588355019659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (936091632425089521162277683676436588355019659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180356666164837037613961729051610454187890625 : Int) * 936091632425089521162277683676436588355019659201 = (180356666164837037613961729051610454187890625 : Int) * 936091632425089521162277683676436588355019659201 := rfl
  have hBridge19 : (q11EdgeS002G005082P03LogP1 * (q11EdgeS002G005082P03LogY ^ 2)) = q11EdgeS002G005082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 1 q11EdgeS002G005082P03LogP1 q11EdgeS002G005082P03LogP2 q11EdgeS002G005082P03LogP1_exact hBridge19
theorem q11EdgeS002G005082P03LogP3_exact : (q11EdgeS002G005082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P03LogP3 := by
  have hBridge1 : q11EdgeS002G005082P03LogP3 = N3.frac (2422134738283695659376985815657406546103980982591562634394775390625) (905685771104646872380650627080160199554094697106844887554987114515728801) := rfl
  have hBridge2 : q11EdgeS002G005082P03LogP2 = N3.frac (180356666164837037613961729051610454187890625) (936091632425089521162277683676436588355019659201) := rfl
  have hBridge3 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt4 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge8 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge10 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge9.trans hBridge8
  have hInt11 : (936091632425089521162277683676436588355019659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (905685771104646872380650627080160199554094697106844887554987114515728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (180356666164837037613961729051610454187890625 : Int) * (13429693450143865350625 : Int) * (905685771104646872380650627080160199554094697106844887554987114515728801 : Int) = (2422134738283695659376985815657406546103980982591562634394775390625 : Int) * 936091632425089521162277683676436588355019659201 * 967518285318210159749601 := rfl
  have hBridge15 : (q11EdgeS002G005082P03LogP2 * (q11EdgeS002G005082P03LogY ^ 2)) = N3.frac (2422134738283695659376985815657406546103980982591562634394775390625) (905685771104646872380650627080160199554094697106844887554987114515728801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (905685771104646872380650627080160199554094697106844887554987114515728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (905685771104646872380650627080160199554094697106844887554987114515728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2422134738283695659376985815657406546103980982591562634394775390625 : Int) * 905685771104646872380650627080160199554094697106844887554987114515728801 = (2422134738283695659376985815657406546103980982591562634394775390625 : Int) * 905685771104646872380650627080160199554094697106844887554987114515728801 := rfl
  have hBridge19 : (q11EdgeS002G005082P03LogP2 * (q11EdgeS002G005082P03LogY ^ 2)) = q11EdgeS002G005082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 2 q11EdgeS002G005082P03LogP2 q11EdgeS002G005082P03LogP3 q11EdgeS002G005082P03LogP2_exact hBridge19
theorem q11EdgeS002G005082P03LogP4_exact : (q11EdgeS002G005082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P03LogP4 := by
  have hBridge1 : q11EdgeS002G005082P03LogP4 = N3.frac (32528527030094473101912713976034240769624960828467892188165126957261606952490386962890625) (876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401) := rfl
  have hBridge2 : q11EdgeS002G005082P03LogP3 = N3.frac (2422134738283695659376985815657406546103980982591562634394775390625) (905685771104646872380650627080160199554094697106844887554987114515728801) := rfl
  have hBridge3 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt4 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge8 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge10 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge9.trans hBridge8
  have hInt11 : (905685771104646872380650627080160199554094697106844887554987114515728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2422134738283695659376985815657406546103980982591562634394775390625 : Int) * (13429693450143865350625 : Int) * (876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401 : Int) = (32528527030094473101912713976034240769624960828467892188165126957261606952490386962890625 : Int) * 905685771104646872380650627080160199554094697106844887554987114515728801 * 967518285318210159749601 := rfl
  have hBridge15 : (q11EdgeS002G005082P03LogP3 * (q11EdgeS002G005082P03LogY ^ 2)) = N3.frac (32528527030094473101912713976034240769624960828467892188165126957261606952490386962890625) (876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32528527030094473101912713976034240769624960828467892188165126957261606952490386962890625 : Int) * 876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401 = (32528527030094473101912713976034240769624960828467892188165126957261606952490386962890625 : Int) * 876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401 := rfl
  have hBridge19 : (q11EdgeS002G005082P03LogP3 * (q11EdgeS002G005082P03LogY ^ 2)) = q11EdgeS002G005082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 3 q11EdgeS002G005082P03LogP3 q11EdgeS002G005082P03LogP4 q11EdgeS002G005082P03LogP3_exact hBridge19
theorem q11EdgeS002G005082P03LogP5_exact : (q11EdgeS002G005082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P03LogP5 := by
  have hBridge1 : q11EdgeS002G005082P03LogP5 = N3.frac (436848146398887426244457688655351804193862799289909590094046796807559707291438691457568586866264438629150390625) (847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001) := rfl
  have hBridge2 : q11EdgeS002G005082P03LogP4 = N3.frac (32528527030094473101912713976034240769624960828467892188165126957261606952490386962890625) (876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401) := rfl
  have hBridge3 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt4 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge8 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge10 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge9.trans hBridge8
  have hInt11 : (876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32528527030094473101912713976034240769624960828467892188165126957261606952490386962890625 : Int) * (13429693450143865350625 : Int) * (847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001 : Int) = (436848146398887426244457688655351804193862799289909590094046796807559707291438691457568586866264438629150390625 : Int) * 876267544296268911402491208501685098547871039627904395781593866936554140577733450795194183958401 * 967518285318210159749601 := rfl
  have hBridge15 : (q11EdgeS002G005082P03LogP4 * (q11EdgeS002G005082P03LogY ^ 2)) = N3.frac (436848146398887426244457688655351804193862799289909590094046796807559707291438691457568586866264438629150390625) (847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436848146398887426244457688655351804193862799289909590094046796807559707291438691457568586866264438629150390625 : Int) * 847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001 = (436848146398887426244457688655351804193862799289909590094046796807559707291438691457568586866264438629150390625 : Int) * 847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001 := rfl
  have hBridge19 : (q11EdgeS002G005082P03LogP4 * (q11EdgeS002G005082P03LogY ^ 2)) = q11EdgeS002G005082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 4 q11EdgeS002G005082P03LogP4 q11EdgeS002G005082P03LogP5 q11EdgeS002G005082P03LogP4_exact hBridge19
theorem q11EdgeS002G005082P03LogP6_exact : (q11EdgeS002G005082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P03LogP6 := by
  have hBridge1 : q11EdgeS002G005082P03LogP6 = N3.frac (5866736690400626867274108790823480164569381037915439890271191995283395580643629143684385000370861854485328883488855421543121337890625) (820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601) := rfl
  have hBridge2 : q11EdgeS002G005082P03LogP5 = N3.frac (436848146398887426244457688655351804193862799289909590094046796807559707291438691457568586866264438629150390625) (847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001) := rfl
  have hBridge3 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hInt4 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge8 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge10 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge9.trans hBridge8
  have hInt11 : (847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436848146398887426244457688655351804193862799289909590094046796807559707291438691457568586866264438629150390625 : Int) * (13429693450143865350625 : Int) * (820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601 : Int) = (5866736690400626867274108790823480164569381037915439890271191995283395580643629143684385000370861854485328883488855421543121337890625 : Int) * 847804871937524864312861539653298898866734358022877463338642370499549742555001857735354996673773637025091387085160348001 * 967518285318210159749601 := rfl
  have hBridge15 : (q11EdgeS002G005082P03LogP5 * (q11EdgeS002G005082P03LogY ^ 2)) = N3.frac (5866736690400626867274108790823480164569381037915439890271191995283395580643629143684385000370861854485328883488855421543121337890625) (820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5866736690400626867274108790823480164569381037915439890271191995283395580643629143684385000370861854485328883488855421543121337890625 : Int) * 820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601 = (5866736690400626867274108790823480164569381037915439890271191995283395580643629143684385000370861854485328883488855421543121337890625 : Int) * 820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601 := rfl
  have hBridge19 : (q11EdgeS002G005082P03LogP5 * (q11EdgeS002G005082P03LogY ^ 2)) = q11EdgeS002G005082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03LogY ^ 2) 5 q11EdgeS002G005082P03LogP5 q11EdgeS002G005082P03LogP6 q11EdgeS002G005082P03LogP5_exact hBridge19
def q11EdgeS002G005082P03LogPositive : QI := ⟨((631979162543 : Rat) / 549755813888), ((315989581273 : Rat) / 274877906944)⟩
theorem q11EdgeS002G005082P03LogPositive_exact : logPos q11EdgeS002G005082P03LogArgument q11EdgeS002G005082P03LogK = q11EdgeS002G005082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P03LogArgument q11EdgeS002G005082P03LogK q11EdgeS002G005082P03LogDown q11EdgeS002G005082P03LogUp q11EdgeS002G005082P03LogY q11EdgeS002G005082P03LogH0 q11EdgeS002G005082P03LogP6 q11EdgeS002G005082P03LogPositive
    q11EdgeS002G005082P03LogDown_exact q11EdgeS002G005082P03LogUp_exact q11EdgeS002G005082P03LogY_exact q11EdgeS002G005082P03LogH0_exact q11EdgeS002G005082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P03LogDown = N3.frac (433869259663) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082P03LogUp = N3.frac (867738519327) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P03LogY = N3.frac (-115886554225) (983625073551) := rfl
  have hBridge7 : q11EdgeS002G005082P03LogH0 = N3.frac (65585561336667247451314639816337002105916526196089338032326293320896657253416164212275398708018015256758485397760844295452) (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077) := rfl
  have hBridge8 : q11EdgeS002G005082P03LogP6 = N3.frac (5866736690400626867274108790823480164569381037915439890271191995283395580643629143684385000370861854485328883488855421543121337890625) (820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (433869259663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433869259662 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983625073551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983625073550 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115886554225 : Int) * 1 < (0 : Int) * 983625073551 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115886554224 rfl
  have hBridge16 : q11EdgeS002G005082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082P03LogY) = N3.frac (115886554225) (983625073551) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115886554225) (983625073551))
  have hInt18 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115886554225 : Int) * (65585561336667247451314639816337002105916526196089338032326293320896657253416164212275398708018015256758485397760844295452 : Int) * (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 : Int) = (-7600484710218752452548267054612282035421234706346740054827535793825345796419251880477357403010224667329219515776482776026680118884700 : Int) * 983625073551 * 65280975139189414552090338553304015212738545567761564677075462528465330176735143045622334743880570050932036805557346796077 := rfl
  have hBridge22 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0) = N3.frac (-7600484710218752452548267054612282035421234706346740054827535793825345796419251880477357403010224667329219515776482776026680118884700) (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7600484710218752452548267054612282035421234706346740054827535793825345796419251880477357403010224667329219515776482776026680118884700 : Int) * (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 : Int) = (-15200969420437504905096534109224564070842469412693480109655071587650691592838503760954714806020449334658439031552965552053360237769400 : Int) * 1 * 64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) = N3.frac (-15200969420437504905096534109224564070842469412693480109655071587650691592838503760954714806020449334658439031552965552053360237769400) (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (806834908838660301775442733442586951245199158729662629822672629761368735665474520281451969182720469057896099816984194538566203082242148212401138112824451151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115886554225 : Int) * (5866736690400626867274108790823480164569381037915439890271191995283395580643629143684385000370861854485328883488855421543121337890625 : Int) * (806834908838660301775442733442586951245199158729662629822672629761368735665474520281451969182720469057896099816984194538566203082242148212401138112824451151 : Int) = (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625 : Int) * 983625073551 * 820266715981418807600567305236508917315777640093431361861179345288871989145915208143593844212224814746014741830325498209475648013316824180897601 := rfl
  have hBridge32 : ((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) = N3.frac (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625) (806834908838660301775442733442586951245199158729662629822672629761368735665474520281451969182720469057896099816984194538566203082242148212401138112824451151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983625073551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115886554225 : Int) * (-115886554225 : Int) * (967518285318210159749601 : Int) = (13429693450143865350625 : Int) * 983625073551 * 983625073551 := rfl
  have hBridge37 : (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) = N3.frac (13429693450143865350625) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082P03LogY ^ 2) = (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogY) := pow_two q11EdgeS002G005082P03LogY
  have hBridge39 : (q11EdgeS002G005082P03LogY ^ 2) = N3.frac (13429693450143865350625) (967518285318210159749601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 967518285318210159749601 - (13429693450143865350625 : Int) * 1) * (967518285318210159749601 : Int) = (954088591868066294398976 : Int) * 1 * 967518285318210159749601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2)) = N3.frac (954088591868066294398976) (967518285318210159749601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (806834908838660301775442733442586951245199158729662629822672629761368735665474520281451969182720469057896099816984194538566203082242148212401138112824451151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (967518285318210159749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (795635590277963289211696527330438405017295914403574676990695791150509591517749067119590668700602972829106433208125985680824176624666402873352017152653131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (954088591868066294398976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625 : Int) * 967518285318210159749601 * (795635590277963289211696527330438405017295914403574676990695791150509591517749067119590668700602972829106433208125985680824176624666402873352017152653131776 : Int) = (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625 : Int) * 806834908838660301775442733442586951245199158729662629822672629761368735665474520281451969182720469057896099816984194538566203082242148212401138112824451151 * (954088591868066294398976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))) = N3.frac (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625) (795635590277963289211696527330438405017295914403574676990695791150509591517749067119590668700602972829106433208125985680824176624666402873352017152653131776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (795635590277963289211696527330438405017295914403574676990695791150509591517749067119590668700602972829106433208125985680824176624666402873352017152653131776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625 : Int) * (397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888 : Int) = (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625 : Int) * 1 * 795635590277963289211696527330438405017295914403574676990695791150509591517749067119590668700602972829106433208125985680824176624666402873352017152653131776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2)))) = N3.frac (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625) (397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G005082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G005082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G005082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G005082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((867738519327 : Int) * 549755813888 - (433869259663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G005082P03LogUp - q11EdgeS002G005082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (867738519326 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (433869259663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (867738519326 : Int) = (1 : Int) * 1099511627776 * (433869259663 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082P03LogUp - q11EdgeS002G005082P03LogDown) / q11EdgeS002G005082P03LogDown) = N3.frac (1) (867738519326) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4375995746528798090664330900317411227595127529219660723448826851327802753347619869157748677853316350560085382644692921244532971435665215803436094339592224768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15200969420437504905096534109224564070842469412693480109655071587650691592838503760954714806020449334658439031552965552053360237769400 : Int) * 397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888 - (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625 : Int) * 64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427) * (4375995746528798090664330900317411227595127529219660723448826851327802753347619869157748677853316350560085382644692921244532971435665215803436094339592224768 : Int) = (-1035933679248532553076303263843565343920608684611517218516601794193578394067513861337059637131067284707152813978101005456353351503934001295011619560704056475 : Int) * 64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 * 397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) = N3.frac (-1035933679248532553076303263843565343920608684611517218516601794193578394067513861337059637131067284707152813978101005456353351503934001295011619560704056475) (4375995746528798090664330900317411227595127529219660723448826851327802753347619869157748677853316350560085382644692921244532971435665215803436094339592224768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4375995746528798090664330900317411227595127529219660723448826851327802753347619869157748677853316350560085382644692921244532971435665215803436094339592224768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2086637376083754582721867990645127881810725941285925256466306138671780945466813978747248019148500609664957705805155239698664174764473541166036650819584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1035933679248532553076303263843565343920608684611517218516601794193578394067513861337059637131067284707152813978101005456353351503934001295011619560704056475 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4375995746528798090664330900317411227595127529219660723448826851327802753347619869157748677853316350560085382644692921244532971435665215803436094339592224768) * (2086637376083754582721867990645127881810725941285925256466306138671780945466813978747248019148500609664957705805155239698664174764473541166036650819584000000000000000000000 : Int) = (2398721956467135621159322174833535776530364513074302973659029904900237994840417586677656357606176069535003734401980961259226668715385935326518378537778269583830189524960681 : Int) * 4375995746528798090664330900317411227595127529219660723448826851327802753347619869157748677853316350560085382644692921244532971435665215803436094339592224768 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) + ((q11EdgeS002G005082P03LogK : Rat) * L2.lo)) = N3.frac (2398721956467135621159322174833535776530364513074302973659029904900237994840417586677656357606176069535003734401980961259226668715385935326518378537778269583830189524960681) (2086637376083754582721867990645127881810725941285925256466306138671780945466813978747248019148500609664957705805155239698664174764473541166036650819584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15200969420437504905096534109224564070842469412693480109655071587650691592838503760954714806020449334658439031552965552053360237769400 : Int) * 397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888 + (679875899595909282428352886326314416494581499425074405808640541116795166198383289160370798631254527409798125123389950991842164099216461181640625 : Int) * 64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427) * (1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256 : Int) = (-345311226411191761095064419876713860140476589149545475176416719088596100720981455893565068256513042379088404791695148901212924194037824561609619138235987575 : Int) * 64212003972766190351320488980290152897693574796222234109919195393139054826244604907296775161017868463507832518968584327839653323259427 * 397817795138981644605848263665219202508647957201787338495347895575254795758874533559795334350301486414553216604062992840412088312333201436676008576326565888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) = N3.frac (-345311226411191761095064419876713860140476589149545475176416719088596100720981455893565068256513042379088404791695148901212924194037824561609619138235987575) (1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (867738519326 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-345311226411191761095064419876713860140476589149545475176416719088596100720981455893565068256513042379088404791695148901212924194037824561609619138235987575 : Int) * 867738519326 + (1 : Int) * 1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256) * (1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256 : Int) = (-345311226409510764785282154811793892136910420187799594566410749657128467267778157740366917913971140597250160957044354782454430514254269798300654840552486519 : Int) * 1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256 * 867738519326 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) + ((q11EdgeS002G005082P03LogUp - q11EdgeS002G005082P03LogDown) / q11EdgeS002G005082P03LogDown)) = N3.frac (-345311226409510764785282154811793892136910420187799594566410749657128467267778157740366917913971140597250160957044354782454430514254269798300654840552486519) (1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (695545792027918194240622663548375960603575313761975085488768712890593648488937992915749339716166869888319235268385079899554724921491180388678883606528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-345311226409510764785282154811793892136910420187799594566410749657128467267778157740366917913971140597250160957044354782454430514254269798300654840552486519 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256) * (695545792027918194240622663548375960603575313761975085488768712890593648488937992915749339716166869888319235268385079899554724921491180388678883606528000000000000000000000 : Int) = (799573985492224162565028446276623485011007481443334243629382718944863673061791811713351388702767127232740716945530216006727211868964771077549837679732116216639760623189533 : Int) * 1458665248842932696888110300105803742531709176406553574482942283775934251115873289719249559284438783520028460881564307081510990478555071934478698113197408256 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) + ((q11EdgeS002G005082P03LogUp - q11EdgeS002G005082P03LogDown) / q11EdgeS002G005082P03LogDown)) + ((q11EdgeS002G005082P03LogK : Rat) * L2.hi)) = N3.frac (799573985492224162565028446276623485011007481443334243629382718944863673061791811713351388702767127232740716945530216006727211868964771077549837679732116216639760623189533) (695545792027918194240622663548375960603575313761975085488768712890593648488937992915749339716166869888319235268385079899554724921491180388678883606528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2086637376083754582721867990645127881810725941285925256466306138671780945466813978747248019148500609664957705805155239698664174764473541166036650819584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1263958325086 : Int) * 2086637376083754582721867990645127881810725941285925256466306138671780945466813978747248019148500609664957705805155239698664174764473541166036650819584000000000000000000000 ≤ (2398721956467135621159322174833535776530364513074302973659029904900237994840417586677656357606176069535003734401980961259226668715385935326518378537778269583830189524960681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 543380637630092247021229386669137643423632415499923509018860071866129109424306745551722464919913966047700799353083531307518978129527846042306093393457773360102548707475456 rfl
  have hInt115 : (2398721956467135621159322174833535776530364513074302973659029904900237994840417586677656357606176069535003734401980961259226668715385935326518378537778269583830189524960681 : Int) * 1099511627776 < ((1263958325086 : Int)+1) * 2086637376083754582721867990645127881810725941285925256466306138671780945466813978747248019148500609664957705805155239698664174764473541166036650819584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1543256738453662335700638603975990238387093525786001747447446066805651836042507233195525554228586643617256906452071708391145196634945695123730557426126226639897451292524543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) + ((q11EdgeS002G005082P03LogK : Rat) * L2.lo))) = N3.frac (1263958325086) 1099511627776 := root129_rdn_cert (1263958325086 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (695545792027918194240622663548375960603575313761975085488768712890593648488937992915749339716166869888319235268385079899554724921491180388678883606528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1263958325092 : Int)-1) * 695545792027918194240622663548375960603575313761975085488768712890593648488937992915749339716166869888319235268385079899554724921491180388678883606528000000000000000000000 < (799573985492224162565028446276623485011007481443334243629382718944863673061791811713351388702767127232740716945530216006727211868964771077549837679732116216639760623189533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198696468610245965813956363859518190613716819328709932073161289820128161029330002014138900429941255587213074694126659976253829272919455459969711188741859806111601795268607 rfl
  have hInt119 : (799573985492224162565028446276623485011007481443334243629382718944863673061791811713351388702767127232740716945530216006727211868964771077549837679732116216639760623189533 : Int) * 1099511627776 ≤ (1263958325092 : Int) * 695545792027918194240622663548375960603575313761975085488768712890593648488937992915749339716166869888319235268385079899554724921491180388678883606528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 496849323417672228426666299688857769989858494433265153415607423070465487459607990901610439286225614301106160574258419923300895648571724928709172417786140193888398204731392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) + ((q11EdgeS002G005082P03LogUp - q11EdgeS002G005082P03LogDown) / q11EdgeS002G005082P03LogDown)) + ((q11EdgeS002G005082P03LogK : Rat) * L2.hi))) = N3.frac (1263958325092) 1099511627776 := root129_rup_cert (1263958325092 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082P03LogPositive.lo = N3.frac (631979162543) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G005082P03LogPositive.hi = N3.frac (315989581273) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1263958325086 : Int) * 549755813888 = (631979162543 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) + ((q11EdgeS002G005082P03LogK : Rat) * L2.lo))) = q11EdgeS002G005082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1263958325092 : Int) * 274877906944 = (315989581273 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082P03LogY * q11EdgeS002G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082P03LogY) * q11EdgeS002G005082P03LogP6) / ((1 : Rat) - (q11EdgeS002G005082P03LogY ^ 2))))) + ((q11EdgeS002G005082P03LogUp - q11EdgeS002G005082P03LogDown) / q11EdgeS002G005082P03LogDown)) + ((q11EdgeS002G005082P03LogK : Rat) * L2.hi))) = q11EdgeS002G005082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082P03LogValue : QI := ⟨((631979162543 : Rat) / 549755813888), ((315989581273 : Rat) / 274877906944)⟩
theorem q11EdgeS002G005082P03LogValue_exact : logI q11EdgeS002G005082P03LogArgument = q11EdgeS002G005082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P03LogArgument q11EdgeS002G005082P03LogK q11EdgeS002G005082P03LogPositive q11EdgeS002G005082P03LogValue q11EdgeS002G005082P03LogK_exact q11EdgeS002G005082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P03LogArgument = N3.frac (7960256057720791614929357247273293184081) (2521610456548911399065774642253001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2521610456548911399065774642253001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2521610456548911399065774642253001562499 rfl
  have hInt7 : (0 : Int) * 2521610456548911399065774642253001562500 < (7960256057720791614929357247273293184081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7960256057720791614929357247273293184080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P03LogPositive.lo = N3.frac (631979162543) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G005082P03LogPositive.hi = N3.frac (315989581273) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G005082P03LogValue.lo = N3.frac (631979162543) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G005082P03LogValue.hi = N3.frac (315989581273) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (631979162543 : Int) * 549755813888 = (631979162543 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G005082P03LogPositive.lo = q11EdgeS002G005082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315989581273 : Int) * 274877906944 = (315989581273 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G005082P03LogPositive.hi = q11EdgeS002G005082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P03AtanMagnitude : Rat := ((29634278737363903997 : Rat) / 2506475417500000000)
def q11EdgeS002G005082P03AtanReduced : Rat := ((2506475417500000000 : Rat) / 29634278737363903997)
def q11EdgeS002G005082P03AtanRatio : Rat := ((2506475417500000000 : Rat) / 29634278737363903997)
def q11EdgeS002G005082P03AtanDown : Rat := ((92996994821 : Rat) / 1099511627776)
def q11EdgeS002G005082P03AtanUp : Rat := ((46498497411 : Rat) / 549755813888)
def q11EdgeS002G005082P03AtanIndex : Nat := 0
theorem q11EdgeS002G005082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P03AtanArgument = q11EdgeS002G005082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P03AtanArgument = N3.frac (29634278737363903997) (2506475417500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2506475417500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506475417499999999 rfl
  have hInt5 : (0 : Int) * 2506475417500000000 ≤ (29634278737363903997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29634278737363903997 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P03AtanMagnitude = N3.frac (29634278737363903997) (2506475417500000000) := rfl
  have hInt8 : (2506475417500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2506475417500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29634278737363903997 : Int) * 2506475417500000000 = (29634278737363903997 : Int) * 2506475417500000000 := rfl
  have hBridge11 : q11EdgeS002G005082P03AtanArgument = q11EdgeS002G005082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P03AtanMagnitude = q11EdgeS002G005082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P03AtanMagnitude = N3.frac (29634278737363903997) (2506475417500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2506475417500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506475417499999999 rfl
  have hInt5 : (1 : Int) * 2506475417500000000 < (29634278737363903997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27127803319863903996 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2506475417500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2506475417500000000 * (29634278737363903997 : Int) = (2506475417500000000 : Int) * 1 * (29634278737363903997 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P03AtanMagnitude) = N3.frac (2506475417500000000) (29634278737363903997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P03AtanReduced = N3.frac (2506475417500000000) (29634278737363903997) := rfl
  have hInt14 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2506475417500000000 : Int) * 29634278737363903997 = (2506475417500000000 : Int) * 29634278737363903997 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P03AtanMagnitude) = q11EdgeS002G005082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P03AtanIndex_exact : atIdx q11EdgeS002G005082P03AtanReduced = q11EdgeS002G005082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P03AtanReduced = N3.frac (2506475417500000000) (29634278737363903997) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29634278737363903997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29634278737363903996 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2506475417500000000 : Int) * 8 < (1 : Int) * 29634278737363903997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9582475397363903996 rfl
  have hBridge13 : q11EdgeS002G005082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082P03AtanIndex]
theorem q11EdgeS002G005082P03AtanRatio_exact : (q11EdgeS002G005082P03AtanReduced - (q11EdgeS002G005082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P03AtanReduced * ((q11EdgeS002G005082P03AtanIndex : Rat) / 4)) = q11EdgeS002G005082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P03AtanReduced = N3.frac (2506475417500000000) (29634278737363903997) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2506475417500000000 : Int) * 1 - (0 : Int) * 29634278737363903997) * (29634278737363903997 : Int) = (2506475417500000000 : Int) * 29634278737363903997 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082P03AtanReduced - ((q11EdgeS002G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2506475417500000000) (29634278737363903997) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2506475417500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29634278737363903997 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082P03AtanReduced * ((q11EdgeS002G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P03AtanReduced * ((q11EdgeS002G005082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2506475417500000000 : Int) * 1 * (29634278737363903997 : Int) = (2506475417500000000 : Int) * 29634278737363903997 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P03AtanReduced - ((q11EdgeS002G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P03AtanReduced * ((q11EdgeS002G005082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2506475417500000000) (29634278737363903997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P03AtanRatio = N3.frac (2506475417500000000) (29634278737363903997) := rfl
  have hInt35 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29634278737363903997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2506475417500000000 : Int) * 29634278737363903997 = (2506475417500000000 : Int) * 29634278737363903997 := rfl
  have hBridge38 : ((q11EdgeS002G005082P03AtanReduced - ((q11EdgeS002G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P03AtanReduced * ((q11EdgeS002G005082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P03AtanDown_exact : rdn q11EdgeS002G005082P03AtanRatio = q11EdgeS002G005082P03AtanDown := by
  have hBridge1 : q11EdgeS002G005082P03AtanRatio = N3.frac (2506475417500000000) (29634278737363903997) := rfl
  have hInt2 : 0 < (29634278737363903997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92996994821 : Int) * 29634278737363903997 ≤ (2506475417500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13252797278649800463 rfl
  have hInt4 : (2506475417500000000 : Int) * 1099511627776 < ((92996994821 : Int)+1) * 29634278737363903997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16381481458714103533 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P03AtanRatio) = N3.frac (92996994821) 1099511627776 := root129_rdn_cert (92996994821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92996994821 : Int) * 1099511627776 = (92996994821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P03AtanRatio) = q11EdgeS002G005082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P03AtanUp_exact : rup q11EdgeS002G005082P03AtanRatio = q11EdgeS002G005082P03AtanUp := by
  have hBridge1 : q11EdgeS002G005082P03AtanRatio = N3.frac (2506475417500000000) (29634278737363903997) := rfl
  have hInt2 : 0 < (29634278737363903997 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92996994822 : Int)-1) * 29634278737363903997 < (2506475417500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13252797278649800462 rfl
  have hInt4 : (2506475417500000000 : Int) * 1099511627776 ≤ (92996994822 : Int) * 29634278737363903997 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16381481458714103534 rfl
  have hBridge5 : (rup q11EdgeS002G005082P03AtanRatio) = N3.frac (92996994822) 1099511627776 := root129_rup_cert (92996994822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P03AtanUp = N3.frac (46498497411) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92996994822 : Int) * 549755813888 = (46498497411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P03AtanRatio) = q11EdgeS002G005082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P03AtanH0 : Rat := ((8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G005082P03AtanH1 : Rat := ((2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G005082P03AtanH2 : Rat := ((1218202967874840244747498328721954493166976861704379816510454846760027021293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G005082P03AtanH3 : Rat := ((143888314290978546642725458247829133960031809170895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G005082P03AtanH4 : Rat := ((13220348046349287014369567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G005082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P03AtanP1 : Rat := ((8648441045737100822041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G005082P03AtanP2 : Rat := ((74795532521590238032828567767543517951405681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G005082P03AtanP3 : Rat := ((646864753497485211781093156963946179520516210287798812756577414921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G005082P03AtanP4 : Rat := ((5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G005082P03AtanP5 : Rat := ((48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G005082P03AtanP6 : Rat := ((418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G005082P03AtanH6_exact : hsum (-q11EdgeS002G005082P03AtanDown ^ 2) 6 0 = q11EdgeS002G005082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge8 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (-8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P03AtanH5_exact : hsum (-q11EdgeS002G005082P03AtanDown ^ 2) 5 1 = q11EdgeS002G005082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge8 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (-8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8648441045737100822041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH6)) = q11EdgeS002G005082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P03AtanDown ^ 2) 5 0 q11EdgeS002G005082P03AtanH6 q11EdgeS002G005082P03AtanH5 q11EdgeS002G005082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ae17ecd26905cb12 : q11EdgeS002G005082P03AtanH4 = N3.frac (13220348046349287014369567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanH4_exact : hsum (-q11EdgeS002G005082P03AtanDown ^ 2) 4 2 = q11EdgeS002G005082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge8 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (-8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P03AtanH4 = N3.frac (13220348046349287014369567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae17ecd26905cb12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8648441045737100822041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8648441045737100822041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH5) = N3.frac (-8648441045737100822041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8648441045737100822041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220348046349287014369567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH5)) = N3.frac (13220348046349287014369567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220348046349287014369567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220348046349287014369567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH5)) = q11EdgeS002G005082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P03AtanDown ^ 2) 4 1 q11EdgeS002G005082P03AtanH5 q11EdgeS002G005082P03AtanH4 q11EdgeS002G005082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_106756ece4532053 : q11EdgeS002G005082P03AtanH3 = N3.frac (143888314290978546642725458247829133960031809170895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanH3_exact : hsum (-q11EdgeS002G005082P03AtanDown ^ 2) 3 3 = q11EdgeS002G005082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge8 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (-8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P03AtanH3 = N3.frac (143888314290978546642725458247829133960031809170895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_106756ece4532053
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P03AtanH4 = N3.frac (13220348046349287014369567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae17ecd26905cb12
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8648441045737100822041 : Int) * (13220348046349287014369567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-114335400682977465634191455868983569415073226247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH4) = N3.frac (-114335400682977465634191455868983569415073226247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-114335400682977465634191455868983569415073226247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143888314290978546642725458247829133960031809170895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH4)) = N3.frac (143888314290978546642725458247829133960031809170895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143888314290978546642725458247829133960031809170895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143888314290978546642725458247829133960031809170895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH4)) = q11EdgeS002G005082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P03AtanDown ^ 2) 3 2 q11EdgeS002G005082P03AtanH4 q11EdgeS002G005082P03AtanH3 q11EdgeS002G005082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e24facf50cb4d1b8 : q11EdgeS002G005082P03AtanH2 = N3.frac (1218202967874840244747498328721954493166976861704379816510454846760027021293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanH2_exact : hsum (-q11EdgeS002G005082P03AtanDown ^ 2) 2 4 = q11EdgeS002G005082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge8 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (-8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P03AtanH2 = N3.frac (1218202967874840244747498328721954493166976861704379816510454846760027021293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e24facf50cb4d1b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P03AtanH3 = N3.frac (143888314290978546642725458247829133960031809170895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_106756ece4532053
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8648441045737100822041 : Int) * (143888314290978546642725458247829133960031809170895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1244409603316019130745367858577607660293895766084824293563650147151696695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH3) = N3.frac (-1244409603316019130745367858577607660293895766084824293563650147151696695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1244409603316019130745367858577607660293895766084824293563650147151696695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218202967874840244747498328721954493166976861704379816510454846760027021293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH3)) = N3.frac (1218202967874840244747498328721954493166976861704379816510454846760027021293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218202967874840244747498328721954493166976861704379816510454846760027021293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218202967874840244747498328721954493166976861704379816510454846760027021293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH3)) = q11EdgeS002G005082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P03AtanDown ^ 2) 2 3 q11EdgeS002G005082P03AtanH3 q11EdgeS002G005082P03AtanH2 q11EdgeS002G005082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a7419ba96fa838f1 : q11EdgeS002G005082P03AtanH1 = N3.frac (2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanH1_exact : hsum (-q11EdgeS002G005082P03AtanDown ^ 2) 1 5 = q11EdgeS002G005082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge8 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (-8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P03AtanH1 = N3.frac (2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7419ba96fa838f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P03AtanH2 = N3.frac (1218202967874840244747498328721954493166976861704379816510454846760027021293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e24facf50cb4d1b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8648441045737100822041 : Int) * (1218202967874840244747498328721954493166976861704379816510454846760027021293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10535556549407523204525440866392784281906681027167019223615711103418547967877098774039442910719013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH2) = N3.frac (-10535556549407523204525440866392784281906681027167019223615711103418547967877098774039442910719013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10535556549407523204525440866392784281906681027167019223615711103418547967877098774039442910719013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH2)) = N3.frac (2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH2)) = q11EdgeS002G005082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P03AtanDown ^ 2) 1 4 q11EdgeS002G005082P03AtanH2 q11EdgeS002G005082P03AtanH1 q11EdgeS002G005082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aa3b28bb83cc447f : q11EdgeS002G005082P03AtanH0 = N3.frac (8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanH0_exact : hsum (-q11EdgeS002G005082P03AtanDown ^ 2) 0 6 = q11EdgeS002G005082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge8 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (-8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P03AtanH0 = N3.frac (8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa3b28bb83cc447f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P03AtanH1 = N3.frac (2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a7419ba96fa838f1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8648441045737100822041 : Int) * (2456529469939243621961724629759439908084217042294766930065217345931245235308762736502481767501026267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21245150297885358088088401179072722042920329513599181170018004590581318704432240028147436553946630635207550114716833550947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH1) = N3.frac (-21245150297885358088088401179072722042920329513599181170018004590581318704432240028147436553946630635207550114716833550947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21245150297885358088088401179072722042920329513599181170018004590581318704432240028147436553946630635207550114716833550947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH1)) = N3.frac (8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P03AtanDown ^ 2)) * q11EdgeS002G005082P03AtanH1)) = q11EdgeS002G005082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P03AtanDown ^ 2) 0 5 q11EdgeS002G005082P03AtanH1 q11EdgeS002G005082P03AtanH0 q11EdgeS002G005082P03AtanH1_exact hBridge33
theorem q11EdgeS002G005082P03AtanP0_exact : (q11EdgeS002G005082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_250914e4dfe5ea5a : q11EdgeS002G005082P03AtanP1 = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanP1_exact : (q11EdgeS002G005082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P03AtanP1 = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_250914e4dfe5ea5a
  have hBridge2 : q11EdgeS002G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge10 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8648441045737100822041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P03AtanP0 * (q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8648441045737100822041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8648441045737100822041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P03AtanP0 * (q11EdgeS002G005082P03AtanDown ^ 2)) = q11EdgeS002G005082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03AtanDown ^ 2) 0 q11EdgeS002G005082P03AtanP0 q11EdgeS002G005082P03AtanP1 q11EdgeS002G005082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_48854b0b32c93947 : q11EdgeS002G005082P03AtanP2 = N3.frac (74795532521590238032828567767543517951405681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanP2_exact : (q11EdgeS002G005082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P03AtanP2 = N3.frac (74795532521590238032828567767543517951405681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48854b0b32c93947
  have hBridge2 : q11EdgeS002G005082P03AtanP1 = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_250914e4dfe5ea5a
  have hBridge3 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge10 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8648441045737100822041 : Int) * (8648441045737100822041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74795532521590238032828567767543517951405681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P03AtanP1 * (q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (74795532521590238032828567767543517951405681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74795532521590238032828567767543517951405681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74795532521590238032828567767543517951405681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P03AtanP1 * (q11EdgeS002G005082P03AtanDown ^ 2)) = q11EdgeS002G005082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03AtanDown ^ 2) 1 q11EdgeS002G005082P03AtanP1 q11EdgeS002G005082P03AtanP2 q11EdgeS002G005082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a01325afbf168efc : q11EdgeS002G005082P03AtanP3 = N3.frac (646864753497485211781093156963946179520516210287798812756577414921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanP3_exact : (q11EdgeS002G005082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P03AtanP3 = N3.frac (646864753497485211781093156963946179520516210287798812756577414921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a01325afbf168efc
  have hBridge2 : q11EdgeS002G005082P03AtanP2 = N3.frac (74795532521590238032828567767543517951405681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_48854b0b32c93947
  have hBridge3 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge10 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74795532521590238032828567767543517951405681 : Int) * (8648441045737100822041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (646864753497485211781093156963946179520516210287798812756577414921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P03AtanP2 * (q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (646864753497485211781093156963946179520516210287798812756577414921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (646864753497485211781093156963946179520516210287798812756577414921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (646864753497485211781093156963946179520516210287798812756577414921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P03AtanP2 * (q11EdgeS002G005082P03AtanDown ^ 2)) = q11EdgeS002G005082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03AtanDown ^ 2) 2 q11EdgeS002G005082P03AtanP2 q11EdgeS002G005082P03AtanP3 q11EdgeS002G005082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_395c5e5cad5fde30 : q11EdgeS002G005082P03AtanP4 = N3.frac (5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanP4_exact : (q11EdgeS002G005082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P03AtanP4 = N3.frac (5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_395c5e5cad5fde30
  have hBridge2 : q11EdgeS002G005082P03AtanP3 = N3.frac (646864753497485211781093156963946179520516210287798812756577414921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a01325afbf168efc
  have hBridge3 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge10 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (646864753497485211781093156963946179520516210287798812756577414921 : Int) * (8648441045737100822041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P03AtanP3 * (q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P03AtanP3 * (q11EdgeS002G005082P03AtanDown ^ 2)) = q11EdgeS002G005082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03AtanDown ^ 2) 3 q11EdgeS002G005082P03AtanP3 q11EdgeS002G005082P03AtanP4 q11EdgeS002G005082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b1e40704f5bda19 : q11EdgeS002G005082P03AtanP5 = N3.frac (48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanP5_exact : (q11EdgeS002G005082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P03AtanP5 = N3.frac (48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b1e40704f5bda19
  have hBridge2 : q11EdgeS002G005082P03AtanP4 = N3.frac (5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_395c5e5cad5fde30
  have hBridge3 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge10 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5594371685188262951400468793085704467875895385364704372774056234998068882212923839073761 : Int) * (8648441045737100822041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P03AtanP4 * (q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P03AtanP4 * (q11EdgeS002G005082P03AtanDown ^ 2)) = q11EdgeS002G005082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03AtanDown ^ 2) 4 q11EdgeS002G005082P03AtanP4 q11EdgeS002G005082P03AtanP5 q11EdgeS002G005082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e0fbb4b3de0fde23 : q11EdgeS002G005082P03AtanP6 = N3.frac (418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanP6_exact : (q11EdgeS002G005082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P03AtanP6 = N3.frac (418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0fbb4b3de0fde23
  have hBridge2 : q11EdgeS002G005082P03AtanP5 = N3.frac (48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1b1e40704f5bda19
  have hBridge3 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92996994821 : Int) * (92996994821 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8648441045737100822041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P03AtanDown ^ 2) = (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanDown) := pow_two q11EdgeS002G005082P03AtanDown
  have hBridge10 : (q11EdgeS002G005082P03AtanDown ^ 2) = N3.frac (8648441045737100822041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48382593707291607829099817627686169102294017517151110557511370527654168567042559006431177579895639829133566201 : Int) * (8648441045737100822041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P03AtanP5 * (q11EdgeS002G005082P03AtanDown ^ 2)) = N3.frac (418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P03AtanP5 * (q11EdgeS002G005082P03AtanDown ^ 2)) = q11EdgeS002G005082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P03AtanDown ^ 2) 5 q11EdgeS002G005082P03AtanP5 q11EdgeS002G005082P03AtanP6 q11EdgeS002G005082P03AtanP5_exact hBridge19
def q11EdgeS002G005082P03AtanSeries : QI := ⟨((13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Rat) / (45045 * 2 ^ 520)), ((13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G005082P03AtanShifted : QI := ⟨((13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Rat) / (45045 * 2 ^ 520)), ((13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G005082P03AtanPositive : QI := ⟨((4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G005082P03AtanValue : QI := ⟨((408583161417 : Rat) / 274877906944), ((817166322835 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0d7ea706d80b3a9f : q11EdgeS002G005082P03AtanSeries.lo = N3.frac (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ea9039350336d8d0 : q11EdgeS002G005082P03AtanSeries.hi = N3.frac (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanSeries_exact : atser q11EdgeS002G005082P03AtanRatio = q11EdgeS002G005082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P03AtanRatio q11EdgeS002G005082P03AtanDown q11EdgeS002G005082P03AtanUp q11EdgeS002G005082P03AtanH0 q11EdgeS002G005082P03AtanP6 q11EdgeS002G005082P03AtanSeries
    q11EdgeS002G005082P03AtanDown_exact q11EdgeS002G005082P03AtanUp_exact q11EdgeS002G005082P03AtanH0_exact q11EdgeS002G005082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P03AtanDown = N3.frac (92996994821) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082P03AtanUp = N3.frac (46498497411) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G005082P03AtanH0 = N3.frac (8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa3b28bb83cc447f
  have hBridge7 : q11EdgeS002G005082P03AtanP6 = N3.frac (418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e0fbb4b3de0fde23
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92996994821 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92996994821 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (92996994821 : Int) * (8926250677273252905069671529811363422509510242639660290788216665822762691583922499363573712561730955290196940770853230996893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (830114488005328442814587447902038511310065758858006941431631139279345349733142060960179640343155036291917827452937081670769174988091153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanH0) = N3.frac (830114488005328442814587447902038511310065758858006941431631139279345349733142060960179640343155036291917827452937081670769174988091153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92996994821 : Int) * (418434009317362306527350566039825660257501042479345711343682707333925324023698129147181268413525887514648245792999132472542993436241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38913105397417008165504635084857085406709729973853814117297021685000312075832601797567805565400877847549171475648275360606573685289941270707861 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanP6) = N3.frac (38913105397417008165504635084857085406709729973853814117297021685000312075832601797567805565400877847549171475648275360606573685289941270707861) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38913105397417008165504635084857085406709729973853814117297021685000312075832601797567805565400877847549171475648275360606573685289941270707861 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (38913105397417008165504635084857085406709729973853814117297021685000312075832601797567805565400877847549171475648275360606573685289941270707861 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanP6) / (13 : Rat)) = N3.frac (38913105397417008165504635084857085406709729973853814117297021685000312075832601797567805565400877847549171475648275360606573685289941270707861) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((830114488005328442814587447902038511310065758858006941431631139279345349733142060960179640343155036291917827452937081670769174988091153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (38913105397417008165504635084857085406709729973853814117297021685000312075832601797567805565400877847549171475648275360606573685289941270707861 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanH0) - ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanP6) / (13 : Rat))) = N3.frac (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((830114488005328442814587447902038511310065758858006941431631139279345349733142060960179640343155036291917827452937081670769174988091153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (38913105397417008165504635084857085406709729973853814117297021685000312075832601797567805565400877847549171475648275360606573685289941270707861 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13046108891215794141893872534897816258218192059448226551328516433069452389654646100172964726716826869850144953004017413197931672604594892007027756225845443530429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanH0) + ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanP6) / (13 : Rat))) = N3.frac (13046108891215794141893872534897816258218192059448226551328516433069452389654646100172964726716826869850144953004017413197931672604594892007027756225845443530429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46498497411 : Int) * 1099511627776 - (92996994821 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G005082P03AtanUp - q11EdgeS002G005082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13046108891215794141893872534897816258218192059448226551328516433069452389654646100172964726716826869850144953004017413197931672604594892007027756225845443530429 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanH0) + ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P03AtanUp - q11EdgeS002G005082P03AtanDown)) = N3.frac (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082P03AtanSeries.lo = N3.frac (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d7ea706d80b3a9f
  have hBridge52 : q11EdgeS002G005082P03AtanSeries.hi = N3.frac (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea9039350336d8d0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanH0) - ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanP6) / (13 : Rat))) = q11EdgeS002G005082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanH0) + ((q11EdgeS002G005082P03AtanDown * q11EdgeS002G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P03AtanUp - q11EdgeS002G005082P03AtanDown)) = q11EdgeS002G005082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c2de459d53eb2658 : q11EdgeS002G005082P03AtanShifted.lo = N3.frac (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95fbaf26d34b6f58 : q11EdgeS002G005082P03AtanShifted.hi = N3.frac (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanShifted_exact : atanS q11EdgeS002G005082P03AtanReduced = q11EdgeS002G005082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P03AtanReduced q11EdgeS002G005082P03AtanRatio q11EdgeS002G005082P03AtanIndex q11EdgeS002G005082P03AtanSeries q11EdgeS002G005082P03AtanShifted
    q11EdgeS002G005082P03AtanIndex_exact q11EdgeS002G005082P03AtanRatio_exact q11EdgeS002G005082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P03AtanSeries.lo = N3.frac (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d7ea706d80b3a9f
  have hBridge5 : q11EdgeS002G005082P03AtanSeries.hi = N3.frac (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea9039350336d8d0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082P03AtanSeries.lo) = N3.frac (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082P03AtanSeries.hi) = N3.frac (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082P03AtanShifted.lo = N3.frac (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2de459d53eb2658
  have hBridge17 : q11EdgeS002G005082P03AtanShifted.hi = N3.frac (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95fbaf26d34b6f58
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082P03AtanSeries.lo) = q11EdgeS002G005082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082P03AtanSeries.hi) = q11EdgeS002G005082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dc92dbf18a9d005b : q11EdgeS002G005082P03AtanPositive.lo = N3.frac (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e947d5ad0cd49448 : q11EdgeS002G005082P03AtanPositive.hi = N3.frac (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P03AtanPositive_exact : atanP q11EdgeS002G005082P03AtanMagnitude = q11EdgeS002G005082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P03AtanMagnitude q11EdgeS002G005082P03AtanReduced q11EdgeS002G005082P03AtanShifted q11EdgeS002G005082P03AtanPositive
    q11EdgeS002G005082P03AtanReduced_exact q11EdgeS002G005082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P03AtanMagnitude = N3.frac (29634278737363903997) (2506475417500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2506475417500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506475417499999999 rfl
  have hInt7 : (1 : Int) * 2506475417500000000 < (29634278737363903997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27127803319863903996 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P03AtanShifted.lo = N3.frac (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2de459d53eb2658
  have hBridge24 : q11EdgeS002G005082P03AtanShifted.hi = N3.frac (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95fbaf26d34b6f58
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13046108891356413305342856404960400305434225235690672154664860058559903114900970970148101069075146058262639948844911817310295433932920346071501297037467284508349 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P03AtanShifted.hi) = N3.frac (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13046108891215524474073468435031229311097053999846358052899797626137619521294369048010279206786369724957576724920533897439605430056345888451388696932839438053699 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P03AtanShifted.lo) = N3.frac (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P03AtanPositive.lo = N3.frac (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc92dbf18a9d005b
  have hBridge46 : q11EdgeS002G005082P03AtanPositive.hi = N3.frac (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e947d5ad0cd49448
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P03AtanShifted.hi) = q11EdgeS002G005082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P03AtanShifted.lo) = q11EdgeS002G005082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P03AtanValue_exact : atanI q11EdgeS002G005082P03AtanArgument = q11EdgeS002G005082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P03AtanArgument q11EdgeS002G005082P03AtanMagnitude q11EdgeS002G005082P03AtanPositive q11EdgeS002G005082P03AtanValue
    q11EdgeS002G005082P03AtanMagnitude_exact q11EdgeS002G005082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P03AtanArgument = N3.frac (29634278737363903997) (2506475417500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2506475417500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2506475417499999999 rfl
  have hInt7 : (0 : Int) * 2506475417500000000 ≤ (29634278737363903997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29634278737363903997 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P03AtanPositive.lo = N3.frac (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc92dbf18a9d005b
  have hBridge10 : q11EdgeS002G005082P03AtanPositive.hi = N3.frac (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e947d5ad0cd49448
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1634332645668 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1400790108339647098125273623076762562083180272098675042398202924307693074554839321016465358904383729922862900898469459319571473714030232694825797142801168320112748749737951232 rfl
  have hInt13 : (4383439816117582835828599912917432407728159793611987420443964621566214731898552059759313866292541975716825417444807743948606675422022248662271330852985652011750019682513186807 : Int) * 1099511627776 < ((1634332645668 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1548207490313987112569608974795221514148792547181522026447294269210113862626131985477872667272023325254370912832049408652632352708157917906917873362467670079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P03AtanPositive.lo) = N3.frac (1634332645668) 1099511627776 := root129_rdn_cert (1634332645668 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1634332645670 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1406445468640893836575261601462708368082161750889360611858061338824493260989659861656219671643471192984180214119978415003982314427179184996866359477464983225878453218101428223 rfl
  have hInt17 : (4383439816120270077040347082343980970366739553964710875786158543898209200092026561148537992040778534163227299072050136888042077047524789169508154888215257438652666562871562249 : Int) * 1099511627776 ≤ (1634332645670 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1542552130012740374119620996409275708149811068390836456987435854693313676191311444838118354532935862193053599610540452968221511995008965604877311027803855174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G005082P03AtanPositive.hi) = N3.frac (1634332645670) 1099511627776 := root129_rup_cert (1634332645670 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P03AtanValue.lo = N3.frac (408583161417) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G005082P03AtanValue.hi = N3.frac (817166322835) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634332645668 : Int) * 274877906944 = (408583161417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P03AtanPositive.lo) = q11EdgeS002G005082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634332645670 : Int) * 549755813888 = (817166322835 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P03AtanPositive.hi) = q11EdgeS002G005082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P03 : EV := ⟨⟨((-291500005129 : Rat) / 549755813888), ((-583000010251 : Rat) / 1099511627776)⟩, ⟨((631979162543 : Rat) / 1099511627776), ((315989581273 : Rat) / 549755813888)⟩, ⟨((408583161417 : Rat) / 274877906944), ((817166322835 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G005082P03AtU_exact : edge q11EdgeS002G005082P03U q11EdgeS002G005082Y = q11EdgeS002G005082P03 := by
  refine q11Edge082_exact q11EdgeS002G005082P03U q11EdgeS002G005082Y q11EdgeS002G005082P03LogArgument q11EdgeS002G005082P03AtanArgument q11EdgeS002G005082P03LogValue q11EdgeS002G005082P03AtanValue q11EdgeS002G005082P03
    q11EdgeS002G005082P03LogArgument_exact q11EdgeS002G005082P03AtanArgument_exact q11EdgeS002G005082P03LogValue_exact q11EdgeS002G005082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P03U = N3.frac (88902836212091711991) (50215639561285201250) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (50215639561285201250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50215639561285201249 rfl
  have hInt18 : (0 : Int) * 50215639561285201250 ≤ (88902836212091711991 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88902836212091711991 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P03LogValue.lo = N3.frac (631979162543) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G005082P03LogValue.hi = N3.frac (315989581273) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (631979162543 : Int) * (1099511627776 : Int) = (631979162543 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.lo) = N3.frac (631979162543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (315989581273 : Int) * (549755813888 : Int) = (315989581273 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.hi) = N3.frac (315989581273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P03AtanValue.lo = N3.frac (408583161417) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G005082P03AtanValue.hi = N3.frac (817166322835) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((631979162543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-467532465233 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.lo) - (1 : Rat)) = N3.frac (-467532465233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50215639561285201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (88902836212091711991 : Int) * (-467532465233 : Int) * (55212679593841594136967249920000 : Int) = (-41564962180444861750639656708903 : Int) * 50215639561285201250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.lo) - (1 : Rat))) = N3.frac (-41564962180444861750639656708903) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86269811865377490839011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (408583161417 : Int) * (86269811865377490839011328 : Int) = (19201943439302718123703125 : Int) * 40172511649028161 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P03AtanValue.lo) = N3.frac (19201943439302718123703125) (86269811865377490839011328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86269811865377490839011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55212679593841594136967249920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41564962180444861750639656708903 : Int) * 86269811865377490839011328 + (19201943439302718123703125 : Int) * 55212679593841594136967249920000) * (55212679593841594136967249920000 : Int) = (-29275718379291122151469656708903 : Int) * 55212679593841594136967249920000 * 86269811865377490839011328 := rfl
  have hBridge57 : ((q11EdgeS002G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P03AtanValue.lo)) = N3.frac (-29275718379291122151469656708903) (55212679593841594136967249920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((315989581273 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233766232615 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.hi) - (1 : Rat)) = N3.frac (-233766232615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50215639561285201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5521267959384159413696724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (88902836212091711991 : Int) * (-233766232615 : Int) * (5521267959384159413696724992000 : Int) = (-4156496218017815324200338157293 : Int) * 50215639561285201250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.hi) - (1 : Rat))) = N3.frac (-4156496218017815324200338157293) (5521267959384159413696724992000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (817166322835 : Int) * (172539623730754981678022656 : Int) = (38403886878652432661484375 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P03AtanValue.hi) = N3.frac (38403886878652432661484375) (172539623730754981678022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5521267959384159413696724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5521267959384159413696724992000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4156496218017815324200338157293 : Int) * 172539623730754981678022656 + (38403886878652432661484375 : Int) * 5521267959384159413696724992000) * (5521267959384159413696724992000 : Int) = (-2927571837900937479032838157293 : Int) * 5521267959384159413696724992000 * 172539623730754981678022656 := rfl
  have hBridge77 : ((q11EdgeS002G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P03AtanValue.hi)) = N3.frac (-2927571837900937479032838157293) (5521267959384159413696724992000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55212679593841594136967249920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-583000010258 : Int) * 55212679593841594136967249920000 ≤ (-29275718379291122151469656708903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55174369730925881692193158070272 rfl
  have hInt80 : (-29275718379291122151469656708903 : Int) * 1099511627776 < ((-583000010258 : Int)+1) * 55212679593841594136967249920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38309862915712444774091849727 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P03AtanValue.lo))) = N3.frac (-583000010258) 1099511627776 := root129_rdn_cert (-583000010258 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5521267959384159413696724992000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-583000010251 : Int)-1) * 5521267959384159413696724992000 < (-2927571837900937479032838157293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3368279183791227072433862213631 rfl
  have hInt84 : (-2927571837900937479032838157293 : Int) * 1099511627776 ≤ (-583000010251 : Int) * 5521267959384159413696724992000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2152988775592932341262862778368 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P03AtanValue.hi))) = N3.frac (-583000010251) 1099511627776 := root129_rup_cert (-583000010251 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P03.g.lo = N3.frac (-291500005129) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-583000010258 : Int) * 549755813888 = (-291500005129 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P03AtanValue.lo))) = q11EdgeS002G005082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P03.g.hi = N3.frac (-583000010251) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-583000010251 : Int) * 1099511627776 = (-583000010251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P03AtanValue.hi))) = q11EdgeS002G005082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P03.l.lo = N3.frac (631979162543) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (631979162543 : Int) * 1099511627776 = (631979162543 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.lo) = q11EdgeS002G005082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P03.l.hi = N3.frac (315989581273) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (315989581273 : Int) * 549755813888 = (315989581273 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P03LogValue.hi) = q11EdgeS002G005082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P03.a.lo = N3.frac (408583161417) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (408583161417 : Int) * 274877906944 = (408583161417 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G005082P03AtanValue.lo = q11EdgeS002G005082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P03.a.hi = N3.frac (817166322835) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (817166322835 : Int) * 549755813888 = (817166322835 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G005082P03AtanValue.hi = q11EdgeS002G005082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P03_exact : edge (q11EdgeS002G005082X - pinnedEdge 3) q11EdgeS002G005082Y = q11EdgeS002G005082P03 := by
  rw [q11EdgeS002G005082P03U_exact]
  exact q11EdgeS002G005082P03AtU_exact

end Li2Lean.P0.Q11Data
end
