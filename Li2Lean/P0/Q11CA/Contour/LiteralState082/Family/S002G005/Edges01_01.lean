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
def q11EdgeS002G005082P01U : Rat := ((202913492204826024607 : Rat) / 100431279122570402500)
def q11EdgeS002G005082P01LogArgument : Rat := ((41400052403425136627947295644307369504449 : Rat) / 10086441826195645596263098569012006250000)
def q11EdgeS002G005082P01AtanArgument : Rat := ((202913492204826024607 : Rat) / 15038852505000000000)
theorem q11EdgeS002G005082P01U_exact : q11EdgeS002G005082X - pinnedEdge 1 = q11EdgeS002G005082P01U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 32 - (12 : Int) * 200862558245140805000) * (100431279122570402500 : Int) = (202913492204826024607 : Int) * 200862558245140805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G005082X - pinnedEdge 1) = N3.frac (202913492204826024607) (100431279122570402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082P01U = N3.frac (202913492204826024607) (100431279122570402500) := rfl
  have hInt9 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (202913492204826024607 : Int) * 100431279122570402500 = (202913492204826024607 : Int) * 100431279122570402500 := rfl
  have hBridge12 : (q11EdgeS002G005082X - pinnedEdge 1) = q11EdgeS002G005082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082P01LogArgument_exact : q11EdgeS002G005082P01U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082P01LogArgument := by
  have hBridge1 : q11EdgeS002G005082P01U = N3.frac (202913492204826024607) (100431279122570402500) := rfl
  have hInt2 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (202913492204826024607 : Int) * (202913492204826024607 : Int) * (10086441826195645596263098569012006250000 : Int) = (41173885318757991852922295644307369504449 : Int) * 100431279122570402500 * 100431279122570402500 := rfl
  have hBridge6 : (q11EdgeS002G005082P01U * q11EdgeS002G005082P01U) = N3.frac (41173885318757991852922295644307369504449) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01U ^ 2) = (q11EdgeS002G005082P01U * q11EdgeS002G005082P01U) := pow_two q11EdgeS002G005082P01U
  have hBridge8 : (q11EdgeS002G005082P01U ^ 2) = N3.frac (41173885318757991852922295644307369504449) (10086441826195645596263098569012006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((41173885318757991852922295644307369504449 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 10086441826195645596263098569012006250000) * (10086441826195645596263098569012006250000 : Int) = (41400052403425136627947295644307369504449 : Int) * 10086441826195645596263098569012006250000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082P01U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (41400052403425136627947295644307369504449) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082P01LogArgument = N3.frac (41400052403425136627947295644307369504449) (10086441826195645596263098569012006250000) := rfl
  have hInt23 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41400052403425136627947295644307369504449 : Int) * 10086441826195645596263098569012006250000 = (41400052403425136627947295644307369504449 : Int) * 10086441826195645596263098569012006250000 := rfl
  have hBridge26 : ((q11EdgeS002G005082P01U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082P01AtanArgument_exact : q11EdgeS002G005082P01U / q11EdgeS002G005082Y = q11EdgeS002G005082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G005082P01U = N3.frac (202913492204826024607) (100431279122570402500) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (202913492204826024607 : Int) * 40172511649028161 * (15038852505000000000 : Int) = (202913492204826024607 : Int) * 100431279122570402500 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082P01U / q11EdgeS002G005082Y) = N3.frac (202913492204826024607) (15038852505000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082P01AtanArgument = N3.frac (202913492204826024607) (15038852505000000000) := rfl
  have hInt10 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202913492204826024607 : Int) * 15038852505000000000 = (202913492204826024607 : Int) * 15038852505000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082P01U / q11EdgeS002G005082Y) = q11EdgeS002G005082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082P01LogK : Int := 2
def q11EdgeS002G005082P01LogDown : Rat := ((564121617321 : Rat) / 549755813888)
def q11EdgeS002G005082P01LogUp : Rat := ((1128243234643 : Rat) / 1099511627776)
def q11EdgeS002G005082P01LogY : Rat := ((14365803433 : Rat) / 1113877431209)
theorem q11EdgeS002G005082P01LogK_exact : logRed q11EdgeS002G005082P01LogArgument = q11EdgeS002G005082P01LogK := by
  have hBridge1 : q11EdgeS002G005082P01LogArgument = N3.frac (41400052403425136627947295644307369504449) (10086441826195645596263098569012006250000) := rfl
  have hInt2 : (10086441826195645596263098569012006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3840334033521197256626074652008335431951 : Int) * 41400052403425136627947295644307369504449 + (15762746960134074109818991451805294742917 : Int) * 10086441826195645596263098569012006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082P01LogArgument.num = (41400052403425136627947295644307369504449 : Int) ∧ q11EdgeS002G005082P01LogArgument.den = (10086441826195645596263098569012006250000 : Nat) := N3.canonical hInt2 (-3840334033521197256626074652008335431951) (15762746960134074109818991451805294742917) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41400052403425136627947295644307369504449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41400052403425136627947295644307369504449 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41400052403425136627947295644307369504449 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10086441826195645596263098569012006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10086441826195645596263098569012006250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10086441826195645596263098569012006250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41400052403425136627947295644307369504449 : Int) * 1 * (40345767304782582385052394276048025000000 : Int) = (41400052403425136627947295644307369504449 : Int) * 10086441826195645596263098569012006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G005082P01LogArgument / pow2z (2 : Int)) = N3.frac (41400052403425136627947295644307369504449) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (41400052403425136627947295644307369504449 : Int) * 3 ≤ (4 : Int) * 40345767304782582385052394276048025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37182912008854919656367690171269991486653 rfl
  have hBridge42 : (q11EdgeS002G005082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt45 : (2 : Int) * 40345767304782582385052394276048025000000 ≤ (41400052403425136627947295644307369504449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43508622600710245113737098380826058513347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G005082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41400052403425136627947295644307369504449 : Int) - (Nat.log2 10086441826195645596263098569012006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G005082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G005082P01LogDown_exact : rdn (q11EdgeS002G005082P01LogArgument / pow2z q11EdgeS002G005082P01LogK) = q11EdgeS002G005082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogArgument = N3.frac (41400052403425136627947295644307369504449) (10086441826195645596263098569012006250000) := rfl
  have hInt10 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41400052403425136627947295644307369504449 : Int) * 1 * (40345767304782582385052394276048025000000 : Int) = (41400052403425136627947295644307369504449 : Int) * 10086441826195645596263098569012006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P01LogArgument / pow2z q11EdgeS002G005082P01LogK) = N3.frac (41400052403425136627947295644307369504449) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40345767304782582385052394276048025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1128243234642 : Int) * 40345767304782582385052394276048025000000 ≤ (41400052403425136627947295644307369504449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40325984896166258754360961373740413975424 rfl
  have hInt18 : (41400052403425136627947295644307369504449 : Int) * 1099511627776 < ((1128243234642 : Int)+1) * 40345767304782582385052394276048025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19782408616323630691432902307611024575 rfl
  have hBridge19 : (rdn (q11EdgeS002G005082P01LogArgument / pow2z q11EdgeS002G005082P01LogK)) = N3.frac (1128243234642) 1099511627776 := root129_rdn_cert (1128243234642 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P01LogDown = N3.frac (564121617321) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128243234642 : Int) * 549755813888 = (564121617321 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G005082P01LogArgument / pow2z q11EdgeS002G005082P01LogK)) = q11EdgeS002G005082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P01LogUp_exact : rup (q11EdgeS002G005082P01LogArgument / pow2z q11EdgeS002G005082P01LogK) = q11EdgeS002G005082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogArgument = N3.frac (41400052403425136627947295644307369504449) (10086441826195645596263098569012006250000) := rfl
  have hInt10 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41400052403425136627947295644307369504449 : Int) * 1 * (40345767304782582385052394276048025000000 : Int) = (41400052403425136627947295644307369504449 : Int) * 10086441826195645596263098569012006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P01LogArgument / pow2z q11EdgeS002G005082P01LogK) = N3.frac (41400052403425136627947295644307369504449) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (40345767304782582385052394276048025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1128243234643 : Int)-1) * 40345767304782582385052394276048025000000 < (41400052403425136627947295644307369504449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40325984896166258754360961373740413975423 rfl
  have hInt18 : (41400052403425136627947295644307369504449 : Int) * 1099511627776 ≤ (1128243234643 : Int) * 40345767304782582385052394276048025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19782408616323630691432902307611024576 rfl
  have hBridge19 : (rup (q11EdgeS002G005082P01LogArgument / pow2z q11EdgeS002G005082P01LogK)) = N3.frac (1128243234643) 1099511627776 := root129_rup_cert (1128243234643 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G005082P01LogUp = N3.frac (1128243234643) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1128243234643 : Int) * 1099511627776 = (1128243234643 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G005082P01LogArgument / pow2z q11EdgeS002G005082P01LogK)) = q11EdgeS002G005082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G005082P01LogY_exact : logCoordinate q11EdgeS002G005082P01LogDown = q11EdgeS002G005082P01LogY := by
  have hBridge1 : q11EdgeS002G005082P01LogDown = N3.frac (564121617321) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((564121617321 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (14365803433 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082P01LogDown - (1 : Rat)) = N3.frac (14365803433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((564121617321 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1113877431209 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082P01LogDown + (1 : Rat)) = N3.frac (1113877431209) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14365803433 : Int) * 549755813888 * (1113877431209 : Int) = (14365803433 : Int) * 549755813888 * (1113877431209 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082P01LogDown - (1 : Rat)) / (q11EdgeS002G005082P01LogDown + (1 : Rat))) = N3.frac (14365803433) (1113877431209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082P01LogDown = ((q11EdgeS002G005082P01LogDown - (1 : Rat)) / (q11EdgeS002G005082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082P01LogDown = N3.frac (14365803433) (1113877431209) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt23 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14365803433 : Int) * 1113877431209 = (14365803433 : Int) * 1113877431209 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082P01LogDown = q11EdgeS002G005082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082P01LogH0 : Rat := ((10188291592574022235108969047007333286799534416045244792042537003511754864018663921984854904339394577014383768938604949265708 : Rat) / 10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465)
def q11EdgeS002G005082P01LogH1 : Rat := ((2737313675351103973407447201328929609105689576097568233381913529788395247730981703028539346064308387 : Rat) / 8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265)
def q11EdgeS002G005082P01LogH2 : Rat := ((1323760033168743044772439206088684981339036682544260859862001227246693595488 : Rat) / 6618013770649811499802754034586796007822795474482976583477392209224795195065)
def q11EdgeS002G005082P01LogH3 : Rat := ((152419664926571552011043223850932992113888447144655 : Rat) / 1066799621617254090943309722930239600931587313452373)
def q11EdgeS002G005082P01LogH4 : Rat := ((13649809636098846150487892 : Rat) / 122831570243919292192966419)
def q11EdgeS002G005082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P01LogP1 : Rat := ((206376308275594585489 : Rat) / 1240722931756760527201681)
def q11EdgeS002G005082P01LogP2 : Rat := ((42591180617463250191972764774853729369121 : Rat) / 1539393393387091040322236252424588168732449225761)
def q11EdgeS002G005082P01LogP3 : Rat := ((8789810620931124668056545942134197690533475141356687471285169 : Rat) / 1909960684170219769062843877225626553484212258148045190036765428347704241)
def q11EdgeS002G005082P01LogP4 : Rat := ((1814008666389377245883558496881663858049984342617125452294571158123007740668312641 : Rat) / 2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121)
def q11EdgeS002G005082P01LogP5 : Rat := ((374368411749374332911691108840595035429777898131047379163890570514544529622472809002731458133453866449 : Rat) / 2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401)
def q11EdgeS002G005082P01LogP6 : Rat := ((77260770751833603392521797712841565518057328041666567087679533120897597502594197239310755701320023919139466259916519358561 : Rat) / 3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081)
theorem q11EdgeS002G005082P01LogH6_exact : hsum (q11EdgeS002G005082P01LogY ^ 2) 6 0 = q11EdgeS002G005082P01LogH6 := by
  have hBridge1 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt2 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge6 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge8 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082P01LogH5_exact : hsum (q11EdgeS002G005082P01LogY ^ 2) 5 1 = q11EdgeS002G005082P01LogH5 := by
  have hBridge1 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt2 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge6 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge8 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (206376308275594585489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1240722931756760527201681 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH6)) = q11EdgeS002G005082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 5 0 q11EdgeS002G005082P01LogH6 q11EdgeS002G005082P01LogH5 q11EdgeS002G005082P01LogH6_exact hBridge32
theorem q11EdgeS002G005082P01LogH4_exact : hsum (q11EdgeS002G005082P01LogY ^ 2) 4 2 = q11EdgeS002G005082P01LogH4 := by
  have hBridge1 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt2 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge6 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge8 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogH4 = N3.frac (13649809636098846150487892) (122831570243919292192966419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13647952249324365799218491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (206376308275594585489 : Int) * (1 : Int) * (13647952249324365799218491 : Int) = (206376308275594585489 : Int) * 1240722931756760527201681 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH5) = N3.frac (206376308275594585489) (13647952249324365799218491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13647952249324365799218491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (122831570243919292192966419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13647952249324365799218491 + (206376308275594585489 : Int) * 9) * (122831570243919292192966419 : Int) = (13649809636098846150487892 : Int) * 9 * 13647952249324365799218491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH5)) = N3.frac (13649809636098846150487892) (122831570243919292192966419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (122831570243919292192966419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122831570243919292192966419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13649809636098846150487892 : Int) * 122831570243919292192966419 = (13649809636098846150487892 : Int) * 122831570243919292192966419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH5)) = q11EdgeS002G005082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 4 1 q11EdgeS002G005082P01LogH5 q11EdgeS002G005082P01LogH4 q11EdgeS002G005082P01LogH5_exact hBridge32
theorem q11EdgeS002G005082P01LogH3_exact : hsum (q11EdgeS002G005082P01LogY ^ 2) 3 3 = q11EdgeS002G005082P01LogH3 := by
  have hBridge1 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt2 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge6 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge8 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogH3 = N3.frac (152419664926571552011043223850932992113888447144655) (1066799621617254090943309722930239600931587313452373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P01LogH4 = N3.frac (13649809636098846150487892) (122831570243919292192966419) := rfl
  have hInt19 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (122831570243919292192966419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152399945945322012991901388990034228704512473350339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (206376308275594585489 : Int) * (13649809636098846150487892 : Int) * (152399945945322012991901388990034228704512473350339 : Int) = (2816997321362717020262122985537629910853399188 : Int) * 1240722931756760527201681 * 122831570243919292192966419 := rfl
  have hBridge23 : ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH4) = N3.frac (2816997321362717020262122985537629910853399188) (152399945945322012991901388990034228704512473350339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152399945945322012991901388990034228704512473350339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1066799621617254090943309722930239600931587313452373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152399945945322012991901388990034228704512473350339 + (2816997321362717020262122985537629910853399188 : Int) * 7) * (1066799621617254090943309722930239600931587313452373 : Int) = (152419664926571552011043223850932992113888447144655 : Int) * 7 * 152399945945322012991901388990034228704512473350339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH4)) = N3.frac (152419664926571552011043223850932992113888447144655) (1066799621617254090943309722930239600931587313452373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1066799621617254090943309722930239600931587313452373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1066799621617254090943309722930239600931587313452373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152419664926571552011043223850932992113888447144655 : Int) * 1066799621617254090943309722930239600931587313452373 = (152419664926571552011043223850932992113888447144655 : Int) * 1066799621617254090943309722930239600931587313452373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH4)) = q11EdgeS002G005082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 3 2 q11EdgeS002G005082P01LogH4 q11EdgeS002G005082P01LogH3 q11EdgeS002G005082P01LogH4_exact hBridge32
theorem q11EdgeS002G005082P01LogH2_exact : hsum (q11EdgeS002G005082P01LogY ^ 2) 2 4 = q11EdgeS002G005082P01LogH2 := by
  have hBridge1 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt2 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge6 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge8 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogH2 = N3.frac (1323760033168743044772439206088684981339036682544260859862001227246693595488) (6618013770649811499802754034586796007822795474482976583477392209224795195065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P01LogH3 = N3.frac (152419664926571552011043223850932992113888447144655) (1066799621617254090943309722930239600931587313452373) := rfl
  have hInt19 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1066799621617254090943309722930239600931587313452373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1323602754129962299960550806917359201564559094896595316695478441844959039013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (206376308275594585489 : Int) * (152419664926571552011043223850932992113888447144655 : Int) * (1323602754129962299960550806917359201564559094896595316695478441844959039013 : Int) = (31455807756148962377679834265155954895517529533108633304557080346911295 : Int) * 1240722931756760527201681 * 1066799621617254090943309722930239600931587313452373 := rfl
  have hBridge23 : ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH3) = N3.frac (31455807756148962377679834265155954895517529533108633304557080346911295) (1323602754129962299960550806917359201564559094896595316695478441844959039013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1323602754129962299960550806917359201564559094896595316695478441844959039013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6618013770649811499802754034586796007822795474482976583477392209224795195065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1323602754129962299960550806917359201564559094896595316695478441844959039013 + (31455807756148962377679834265155954895517529533108633304557080346911295 : Int) * 5) * (6618013770649811499802754034586796007822795474482976583477392209224795195065 : Int) = (1323760033168743044772439206088684981339036682544260859862001227246693595488 : Int) * 5 * 1323602754129962299960550806917359201564559094896595316695478441844959039013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH3)) = N3.frac (1323760033168743044772439206088684981339036682544260859862001227246693595488) (6618013770649811499802754034586796007822795474482976583477392209224795195065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6618013770649811499802754034586796007822795474482976583477392209224795195065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6618013770649811499802754034586796007822795474482976583477392209224795195065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1323760033168743044772439206088684981339036682544260859862001227246693595488 : Int) * 6618013770649811499802754034586796007822795474482976583477392209224795195065 = (1323760033168743044772439206088684981339036682544260859862001227246693595488 : Int) * 6618013770649811499802754034586796007822795474482976583477392209224795195065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH3)) = q11EdgeS002G005082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 2 3 q11EdgeS002G005082P01LogH3 q11EdgeS002G005082P01LogH2 q11EdgeS002G005082P01LogH3_exact hBridge32
theorem q11EdgeS002G005082P01LogH1_exact : hsum (q11EdgeS002G005082P01LogY ^ 2) 1 5 = q11EdgeS002G005082P01LogH1 := by
  have hBridge1 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt2 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge6 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge8 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogH1 = N3.frac (2737313675351103973407447201328929609105689576097568233381913529788395247730981703028539346064308387) (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P01LogH2 = N3.frac (1323760033168743044772439206088684981339036682544260859862001227246693595488) (6618013770649811499802754034586796007822795474482976583477392209224795195065) := rfl
  have hInt19 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6618013770649811499802754034586796007822795474482976583477392209224795195065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (206376308275594585489 : Int) * (1323760033168743044772439206088684981339036682544260859862001227246693595488 : Int) * (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 : Int) = (273192708688143828208859334122246078357262669225284117547576456340196575409120712498306400673632 : Int) * 1240722931756760527201681 * 6618013770649811499802754034586796007822795474482976583477392209224795195065 := rfl
  have hBridge23 : ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH2) = N3.frac (273192708688143828208859334122246078357262669225284117547576456340196575409120712498306400673632) (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 + (273192708688143828208859334122246078357262669225284117547576456340196575409120712498306400673632 : Int) * 3) * (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 : Int) = (2737313675351103973407447201328929609105689576097568233381913529788395247730981703028539346064308387 : Int) * 3 * 8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH2)) = N3.frac (2737313675351103973407447201328929609105689576097568233381913529788395247730981703028539346064308387) (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2737313675351103973407447201328929609105689576097568233381913529788395247730981703028539346064308387 : Int) * 8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 = (2737313675351103973407447201328929609105689576097568233381913529788395247730981703028539346064308387 : Int) * 8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH2)) = q11EdgeS002G005082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 1 4 q11EdgeS002G005082P01LogH2 q11EdgeS002G005082P01LogH1 q11EdgeS002G005082P01LogH2_exact hBridge32
theorem q11EdgeS002G005082P01LogH0_exact : hsum (q11EdgeS002G005082P01LogY ^ 2) 0 6 = q11EdgeS002G005082P01LogH0 := by
  have hBridge1 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt2 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge6 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge8 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082P01LogH0 = N3.frac (10188291592574022235108969047007333286799534416045244792042537003511754864018663921984854904339394577014383768938604949265708) (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082P01LogH1 = N3.frac (2737313675351103973407447201328929609105689576097568233381913529788395247730981703028539346064308387) (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265) := rfl
  have hInt19 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (206376308275594585489 : Int) * (2737313675351103973407447201328929609105689576097568233381913529788395247730981703028539346064308387 : Int) * (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 : Int) = (564916690911260269467717749204963476675014882074642498499559107752759504343139023267499739102679892498215389452731196243 : Int) * 1240722931756760527201681 * 8211121447927247488737715025984422089081996940285028847793097859996165153466717746948123118990904265 := rfl
  have hBridge23 : ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH1) = N3.frac (564916690911260269467717749204963476675014882074642498499559107752759504343139023267499739102679892498215389452731196243) (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 + (564916690911260269467717749204963476675014882074642498499559107752759504343139023267499739102679892498215389452731196243 : Int) * 1) * (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 : Int) = (10188291592574022235108969047007333286799534416045244792042537003511754864018663921984854904339394577014383768938604949265708 : Int) * 1 * 10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH1)) = N3.frac (10188291592574022235108969047007333286799534416045244792042537003511754864018663921984854904339394577014383768938604949265708) (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10188291592574022235108969047007333286799534416045244792042537003511754864018663921984854904339394577014383768938604949265708 : Int) * 10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 = (10188291592574022235108969047007333286799534416045244792042537003511754864018663921984854904339394577014383768938604949265708 : Int) * 10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082P01LogY ^ 2) * q11EdgeS002G005082P01LogH1)) = q11EdgeS002G005082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 0 5 q11EdgeS002G005082P01LogH1 q11EdgeS002G005082P01LogH0 q11EdgeS002G005082P01LogH1_exact hBridge32
theorem q11EdgeS002G005082P01LogP0_exact : (q11EdgeS002G005082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P01LogP0 := by
  have hBridge1 : q11EdgeS002G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082P01LogP1_exact : (q11EdgeS002G005082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P01LogP1 := by
  have hBridge1 : q11EdgeS002G005082P01LogP1 = N3.frac (206376308275594585489) (1240722931756760527201681) := rfl
  have hBridge2 : q11EdgeS002G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt4 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge8 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge10 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (206376308275594585489 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1 * 1240722931756760527201681 := rfl
  have hBridge15 : (q11EdgeS002G005082P01LogP0 * (q11EdgeS002G005082P01LogY ^ 2)) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (206376308275594585489 : Int) * 1240722931756760527201681 = (206376308275594585489 : Int) * 1240722931756760527201681 := rfl
  have hBridge19 : (q11EdgeS002G005082P01LogP0 * (q11EdgeS002G005082P01LogY ^ 2)) = q11EdgeS002G005082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 0 q11EdgeS002G005082P01LogP0 q11EdgeS002G005082P01LogP1 q11EdgeS002G005082P01LogP0_exact hBridge19
theorem q11EdgeS002G005082P01LogP2_exact : (q11EdgeS002G005082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P01LogP2 := by
  have hBridge1 : q11EdgeS002G005082P01LogP2 = N3.frac (42591180617463250191972764774853729369121) (1539393393387091040322236252424588168732449225761) := rfl
  have hBridge2 : q11EdgeS002G005082P01LogP1 = N3.frac (206376308275594585489) (1240722931756760527201681) := rfl
  have hBridge3 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt4 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge8 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge10 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge9.trans hBridge8
  have hInt11 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1539393393387091040322236252424588168732449225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (206376308275594585489 : Int) * (206376308275594585489 : Int) * (1539393393387091040322236252424588168732449225761 : Int) = (42591180617463250191972764774853729369121 : Int) * 1240722931756760527201681 * 1240722931756760527201681 := rfl
  have hBridge15 : (q11EdgeS002G005082P01LogP1 * (q11EdgeS002G005082P01LogY ^ 2)) = N3.frac (42591180617463250191972764774853729369121) (1539393393387091040322236252424588168732449225761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1539393393387091040322236252424588168732449225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1539393393387091040322236252424588168732449225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42591180617463250191972764774853729369121 : Int) * 1539393393387091040322236252424588168732449225761 = (42591180617463250191972764774853729369121 : Int) * 1539393393387091040322236252424588168732449225761 := rfl
  have hBridge19 : (q11EdgeS002G005082P01LogP1 * (q11EdgeS002G005082P01LogY ^ 2)) = q11EdgeS002G005082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 1 q11EdgeS002G005082P01LogP1 q11EdgeS002G005082P01LogP2 q11EdgeS002G005082P01LogP1_exact hBridge19
theorem q11EdgeS002G005082P01LogP3_exact : (q11EdgeS002G005082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P01LogP3 := by
  have hBridge1 : q11EdgeS002G005082P01LogP3 = N3.frac (8789810620931124668056545942134197690533475141356687471285169) (1909960684170219769062843877225626553484212258148045190036765428347704241) := rfl
  have hBridge2 : q11EdgeS002G005082P01LogP2 = N3.frac (42591180617463250191972764774853729369121) (1539393393387091040322236252424588168732449225761) := rfl
  have hBridge3 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt4 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge8 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge10 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge9.trans hBridge8
  have hInt11 : (1539393393387091040322236252424588168732449225761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1909960684170219769062843877225626553484212258148045190036765428347704241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42591180617463250191972764774853729369121 : Int) * (206376308275594585489 : Int) * (1909960684170219769062843877225626553484212258148045190036765428347704241 : Int) = (8789810620931124668056545942134197690533475141356687471285169 : Int) * 1539393393387091040322236252424588168732449225761 * 1240722931756760527201681 := rfl
  have hBridge15 : (q11EdgeS002G005082P01LogP2 * (q11EdgeS002G005082P01LogY ^ 2)) = N3.frac (8789810620931124668056545942134197690533475141356687471285169) (1909960684170219769062843877225626553484212258148045190036765428347704241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1909960684170219769062843877225626553484212258148045190036765428347704241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1909960684170219769062843877225626553484212258148045190036765428347704241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8789810620931124668056545942134197690533475141356687471285169 : Int) * 1909960684170219769062843877225626553484212258148045190036765428347704241 = (8789810620931124668056545942134197690533475141356687471285169 : Int) * 1909960684170219769062843877225626553484212258148045190036765428347704241 := rfl
  have hBridge19 : (q11EdgeS002G005082P01LogP2 * (q11EdgeS002G005082P01LogY ^ 2)) = q11EdgeS002G005082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 2 q11EdgeS002G005082P01LogP2 q11EdgeS002G005082P01LogP3 q11EdgeS002G005082P01LogP2_exact hBridge19
theorem q11EdgeS002G005082P01LogP4_exact : (q11EdgeS002G005082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P01LogP4 := by
  have hBridge1 : q11EdgeS002G005082P01LogP4 = N3.frac (1814008666389377245883558496881663858049984342617125452294571158123007740668312641) (2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121) := rfl
  have hBridge2 : q11EdgeS002G005082P01LogP3 = N3.frac (8789810620931124668056545942134197690533475141356687471285169) (1909960684170219769062843877225626553484212258148045190036765428347704241) := rfl
  have hBridge3 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt4 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge8 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge10 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge9.trans hBridge8
  have hInt11 : (1909960684170219769062843877225626553484212258148045190036765428347704241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8789810620931124668056545942134197690533475141356687471285169 : Int) * (206376308275594585489 : Int) * (2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121 : Int) = (1814008666389377245883558496881663858049984342617125452294571158123007740668312641 : Int) * 1909960684170219769062843877225626553484212258148045190036765428347704241 * 1240722931756760527201681 := rfl
  have hBridge15 : (q11EdgeS002G005082P01LogP3 * (q11EdgeS002G005082P01LogY ^ 2)) = N3.frac (1814008666389377245883558496881663858049984342617125452294571158123007740668312641) (2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1814008666389377245883558496881663858049984342617125452294571158123007740668312641 : Int) * 2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121 = (1814008666389377245883558496881663858049984342617125452294571158123007740668312641 : Int) * 2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121 := rfl
  have hBridge19 : (q11EdgeS002G005082P01LogP3 * (q11EdgeS002G005082P01LogY ^ 2)) = q11EdgeS002G005082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 3 q11EdgeS002G005082P01LogP3 q11EdgeS002G005082P01LogP4 q11EdgeS002G005082P01LogP3_exact hBridge19
theorem q11EdgeS002G005082P01LogP5_exact : (q11EdgeS002G005082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P01LogP5 := by
  have hBridge1 : q11EdgeS002G005082P01LogP5 = N3.frac (374368411749374332911691108840595035429777898131047379163890570514544529622472809002731458133453866449) (2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401) := rfl
  have hBridge2 : q11EdgeS002G005082P01LogP4 = N3.frac (1814008666389377245883558496881663858049984342617125452294571158123007740668312641) (2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121) := rfl
  have hBridge3 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt4 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge8 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge10 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge9.trans hBridge8
  have hInt11 : (2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1814008666389377245883558496881663858049984342617125452294571158123007740668312641 : Int) * (206376308275594585489 : Int) * (2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401 : Int) = (374368411749374332911691108840595035429777898131047379163890570514544529622472809002731458133453866449 : Int) * 2369732019603823229072933629432733647642711959678219003692091734486627749918244660013888346029121 * 1240722931756760527201681 := rfl
  have hBridge15 : (q11EdgeS002G005082P01LogP4 * (q11EdgeS002G005082P01LogY ^ 2)) = N3.frac (374368411749374332911691108840595035429777898131047379163890570514544529622472809002731458133453866449) (2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (374368411749374332911691108840595035429777898131047379163890570514544529622472809002731458133453866449 : Int) * 2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401 = (374368411749374332911691108840595035429777898131047379163890570514544529622472809002731458133453866449 : Int) * 2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401 := rfl
  have hBridge19 : (q11EdgeS002G005082P01LogP4 * (q11EdgeS002G005082P01LogY ^ 2)) = q11EdgeS002G005082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 4 q11EdgeS002G005082P01LogP4 q11EdgeS002G005082P01LogP5 q11EdgeS002G005082P01LogP4_exact hBridge19
theorem q11EdgeS002G005082P01LogP6_exact : (q11EdgeS002G005082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P01LogP6 := by
  have hBridge1 : q11EdgeS002G005082P01LogP6 = N3.frac (77260770751833603392521797712841565518057328041666567087679533120897597502594197239310755701320023919139466259916519358561) (3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081) := rfl
  have hBridge2 : q11EdgeS002G005082P01LogP5 = N3.frac (374368411749374332911691108840595035429777898131047379163890570514544529622472809002731458133453866449) (2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401) := rfl
  have hBridge3 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hInt4 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge8 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge10 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge9.trans hBridge8
  have hInt11 : (2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (374368411749374332911691108840595035429777898131047379163890570514544529622472809002731458133453866449 : Int) * (206376308275594585489 : Int) * (3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081 : Int) = (77260770751833603392521797712841565518057328041666567087679533120897597502594197239310755701320023919139466259916519358561 : Int) * 2940180858840724668063348146972042806153783376959067864226273432728427735790568768531482656450300691810067980822266152401 * 1240722931756760527201681 := rfl
  have hBridge15 : (q11EdgeS002G005082P01LogP5 * (q11EdgeS002G005082P01LogY ^ 2)) = N3.frac (77260770751833603392521797712841565518057328041666567087679533120897597502594197239310755701320023919139466259916519358561) (3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77260770751833603392521797712841565518057328041666567087679533120897597502594197239310755701320023919139466259916519358561 : Int) * 3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081 = (77260770751833603392521797712841565518057328041666567087679533120897597502594197239310755701320023919139466259916519358561 : Int) * 3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081 := rfl
  have hBridge19 : (q11EdgeS002G005082P01LogP5 * (q11EdgeS002G005082P01LogY ^ 2)) = q11EdgeS002G005082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01LogY ^ 2) 5 q11EdgeS002G005082P01LogP5 q11EdgeS002G005082P01LogP6 q11EdgeS002G005082P01LogP5_exact hBridge19
def q11EdgeS002G005082P01LogPositive : QI := ⟨((1552609394289 : Rat) / 1099511627776), ((1552609394291 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P01LogPositive_exact : logPos q11EdgeS002G005082P01LogArgument q11EdgeS002G005082P01LogK = q11EdgeS002G005082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082P01LogArgument q11EdgeS002G005082P01LogK q11EdgeS002G005082P01LogDown q11EdgeS002G005082P01LogUp q11EdgeS002G005082P01LogY q11EdgeS002G005082P01LogH0 q11EdgeS002G005082P01LogP6 q11EdgeS002G005082P01LogPositive
    q11EdgeS002G005082P01LogDown_exact q11EdgeS002G005082P01LogUp_exact q11EdgeS002G005082P01LogY_exact q11EdgeS002G005082P01LogH0_exact q11EdgeS002G005082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P01LogDown = N3.frac (564121617321) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G005082P01LogUp = N3.frac (1128243234643) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P01LogY = N3.frac (14365803433) (1113877431209) := rfl
  have hBridge7 : q11EdgeS002G005082P01LogH0 = N3.frac (10188291592574022235108969047007333286799534416045244792042537003511754864018663921984854904339394577014383768938604949265708) (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465) := rfl
  have hBridge8 : q11EdgeS002G005082P01LogP6 = N3.frac (77260770751833603392521797712841565518057328041666567087679533120897597502594197239310755701320023919139466259916519358561) (3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (564121617321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564121617320 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1113877431209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1113877431208 rfl
  have hInt15 : (0 : Int) * 1113877431209 ≤ (14365803433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14365803433 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G005082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14365803433 : Int) * (10188291592574022235108969047007333286799534416045244792042537003511754864018663921984854904339394577014383768938604949265708 : Int) * (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 : Int) = (146362994337004925931746760664588686907679925096824427916850049167078701081373770346523272758765761211614817238197689746392098815575564 : Int) * 1113877431209 * 10187726675883110974839501329258128323322859401163170149544037444404002104514320782961587404600291897121885553549152218069465 := rfl
  have hBridge21 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0) = N3.frac (146362994337004925931746760664588686907679925096824427916850049167078701081373770346523272758765761211614817238197689746392098815575564) (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (146362994337004925931746760664588686907679925096824427916850049167078701081373770346523272758765761211614817238197689746392098815575564 : Int) * (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 : Int) = (292725988674009851863493521329177373815359850193648855833700098334157402162747540693046545517531522423229634476395379492784197631151128 : Int) * 1 * 11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) = N3.frac (292725988674009851863493521329177373815359850193648855833700098334157402162747540693046545517531522423229634476395379492784197631151128) (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4063368969196172488183772493003124334925322925332934187982973790860236095417477479138316909609929724709853560522274088248644936140466051607713848850199601929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14365803433 : Int) * (77260770751833603392521797712841565518057328041666567087679533120897597502594197239310755701320023919139466259916519358561 : Int) * (4063368969196172488183772493003124334925322925332934187982973790860236095417477479138316909609929724709853560522274088248644936140466051607713848850199601929 : Int) = (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913 : Int) * 1113877431209 * 3647949815075973989128157431241947330375307634080697064110017060271367083494451158053831344372286661166802694953258573566891754596458535209386081 := rfl
  have hBridge31 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) = N3.frac (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913) (4063368969196172488183772493003124334925322925332934187982973790860236095417477479138316909609929724709853560522274088248644936140466051607713848850199601929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1113877431209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14365803433 : Int) * (14365803433 : Int) * (1240722931756760527201681 : Int) = (206376308275594585489 : Int) * 1113877431209 * 1113877431209 := rfl
  have hBridge36 : (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) = N3.frac (206376308275594585489) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G005082P01LogY ^ 2) = (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogY) := pow_two q11EdgeS002G005082P01LogY
  have hBridge38 : (q11EdgeS002G005082P01LogY ^ 2) = N3.frac (206376308275594585489) (1240722931756760527201681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1240722931756760527201681 - (206376308275594585489 : Int) * 1) * (1240722931756760527201681 : Int) = (1240516555448484932616192 : Int) * 1 * 1240722931756760527201681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2)) = N3.frac (1240516555448484932616192) (1240722931756760527201681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4063368969196172488183772493003124334925322925332934187982973790860236095417477479138316909609929724709853560522274088248644936140466051607713848850199601929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1240722931756760527201681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4062693086559074010157964232761351583813711376077526993646891863361846665548457063132517417517132723847955969486967748522289399705009756800459262872233443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1240516555448484932616192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913 : Int) * 1240722931756760527201681 * (4062693086559074010157964232761351583813711376077526993646891863361846665548457063132517417517132723847955969486967748522289399705009756800459262872233443328 : Int) = (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913 : Int) * 4063368969196172488183772493003124334925322925332934187982973790860236095417477479138316909609929724709853560522274088248644936140466051607713848850199601929 * (1240516555448484932616192 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))) = N3.frac (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913) (4062693086559074010157964232761351583813711376077526993646891863361846665548457063132517417517132723847955969486967748522289399705009756800459262872233443328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4062693086559074010157964232761351583813711376077526993646891863361846665548457063132517417517132723847955969486967748522289399705009756800459262872233443328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913 : Int) * (2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664 : Int) = (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913 : Int) * 1 * 4062693086559074010157964232761351583813711376077526993646891863361846665548457063132517417517132723847955969486967748522289399705009756800459262872233443328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2)))) = N3.frac (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913) (2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G005082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G005082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G005082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G005082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1128243234643 : Int) * 549755813888 - (564121617321 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G005082P01LogUp - q11EdgeS002G005082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1128243234642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (564121617321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1128243234642 : Int) = (1 : Int) * 1099511627776 * (564121617321 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G005082P01LogUp - q11EdgeS002G005082P01LogDown) / q11EdgeS002G005082P01LogDown) = N3.frac (1) (1128243234642) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((292725988674009851863493521329177373815359850193648855833700098334157402162747540693046545517531522423229634476395379492784197631151128 : Int) * 2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664 - (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913 : Int) * 11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185) * (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) = (60521905860022485795870852106671309894768531729469910541794881021848368600307390729982842403499474881690876268462891384420477573691298956090453211232569044581 : Int) * 11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 * 2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) = N3.frac (60521905860022485795870852106671309894768531729469910541794881021848368600307390729982842403499474881690876268462891384420477573691298956090453211232569044581) (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G005082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((60521905860022485795870852106671309894768531729469910541794881021848368600307390729982842403499474881690876268462891384420477573691298956090453211232569044581 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920) * (223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 : Int) = (315957357821015462433665169917072902898588600428493491735131046958264780147430635674261658977772803210700205599901462536395226064822580615588099631753410667996872400806989653 : Int) * 2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) + ((q11EdgeS002G005082P01LogK : Rat) * L2.lo)) = N3.frac (315957357821015462433665169917072902898588600428493491735131046958264780147430635674261658977772803210700205599901462536395226064822580615588099631753410667996872400806989653) (223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((292725988674009851863493521329177373815359850193648855833700098334157402162747540693046545517531522423229634476395379492784197631151128 : Int) * 2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664 + (1109913045702917170661050088110470910104402386671780736509511448912027910244219945106369576807847522249215858802496404094626571739913 : Int) * 11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185) * (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) = (60521905860022485795873416005806883633432758755173445729597222191361580413808727701429829187972139029764071982185317512196873262325132722783911798613288243611 : Int) * 11347878819592084184201699571696584890466152832916307992833100811195239016175441576278654593557102487777703180761816685582940267320933185 * 2031346543279537005078982116380675791906855688038763496823445931680923332774228531566258708758566361923977984743483874261144699852504878400229631436116721664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) = N3.frac (60521905860022485795873416005806883633432758755173445729597222191361580413808727701429829187972139029764071982185317512196873262325132722783911798613288243611) (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1128243234642 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((60521905860022485795873416005806883633432758755173445729597222191361580413808727701429829187972139029764071982185317512196873262325132722783911798613288243611 : Int) * 1128243234642 + (1 : Int) * 2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920) * (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) = (60521905862102006581329163659422889586629731100322880123722589450424260749610524917232569948227094159884943555242404440383206234277168696913614436086402601371 : Int) * 2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 * 1128243234642 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) + ((q11EdgeS002G005082P01LogUp - q11EdgeS002G005082P01LogDown) / q11EdgeS002G005082P01LogDown)) = N3.frac (60521905862102006581329163659422889586629731100322880123722589450424260749610524917232569948227094159884943555242404440383206234277168696913614436086402601371) (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G005082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((60521905862102006581329163659422889586629731100322880123722589450424260749610524917232569948227094159884943555242404440383206234277168696913614436086402601371 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920) * (223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 : Int) = (315957357821213780990465127389657370803022198761822914748935725404838555994576221143453463905926421754907981183551269641651031824762090721709773738495613410181943435106594987 : Int) * 2346205257487865240866224344419680539652418319684771838831080051091466449354233953959028808616144148022194572378723874771622128329643134552265224308714813521920 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) + ((q11EdgeS002G005082P01LogUp - q11EdgeS002G005082P01LogDown) / q11EdgeS002G005082P01LogDown)) + ((q11EdgeS002G005082P01LogK : Rat) * L2.hi)) = N3.frac (315957357821213780990465127389657370803022198761822914748935725404838555994576221143453463905926421754907981183551269641651031824762090721709773738495613410181943435106594987) (223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1552609394289 : Int) * 223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 ≤ (315957357821015462433665169917072902898588600428493491735131046958264780147430635674261658977772803210700205599901462536395226064822580615588099631753410667996872400806989653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18027835858691838775561771513371645776568196405070495684847489621908961893461399127049097667731801853888071197295307232245033919388754220583506547822794688262289368419401728 rfl
  have hInt114 : (315957357821015462433665169917072902898588600428493491735131046958264780147430635674261658977772803210700205599901462536395226064822580615588099631753410667996872400806989653 : Int) * 1099511627776 < ((1552609394289 : Int)+1) * 223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205723733649657125998209928813517443774634417395433410453675617057193597134614196152551885819983361188389700979325545693210262437732058629630996197682997311737710631580598271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) + ((q11EdgeS002G005082P01LogK : Rat) * L2.lo))) = N3.frac (1552609394289) 1099511627776 := root129_rdn_cert (1552609394289 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1552609394291 : Int)-1) * 223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 < (315957357821213780990465127389657370803022198761822914748935725404838555994576221143453463905926421754907981183551269641651031824762090721709773738495613410181943435106594987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12329825555651228290713270445095867009360114147824307262919714712402445348999939561091969906487387146518160468896010292357185640112340788679117258035318657209278229131558911 rfl
  have hInt118 : (315957357821213780990465127389657370803022198761822914748935725404838555994576221143453463905926421754907981183551269641651031824762090721709773738495613410181943435106594987 : Int) * 1099511627776 ≤ (1552609394291 : Int) * 223751569508348964773771700326889089551202613800503906138523106679102559028075595279600983487715163042277772176620852925455296357120812850214502745505792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211421743952697736483058429881793222541842499652679598875603391966700113679075655718509013581227775895759611707724842633098110717008472061535385487470473342790721770868441088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) + ((q11EdgeS002G005082P01LogUp - q11EdgeS002G005082P01LogDown) / q11EdgeS002G005082P01LogDown)) + ((q11EdgeS002G005082P01LogK : Rat) * L2.hi))) = N3.frac (1552609394291) 1099511627776 := root129_rup_cert (1552609394291 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G005082P01LogPositive.lo = N3.frac (1552609394289) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G005082P01LogPositive.hi = N3.frac (1552609394291) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1552609394289 : Int) * 1099511627776 = (1552609394289 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) + ((q11EdgeS002G005082P01LogK : Rat) * L2.lo))) = q11EdgeS002G005082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1552609394291 : Int) * 1099511627776 = (1552609394291 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G005082P01LogY * q11EdgeS002G005082P01LogP6) / ((1 : Rat) - (q11EdgeS002G005082P01LogY ^ 2))))) + ((q11EdgeS002G005082P01LogUp - q11EdgeS002G005082P01LogDown) / q11EdgeS002G005082P01LogDown)) + ((q11EdgeS002G005082P01LogK : Rat) * L2.hi))) = q11EdgeS002G005082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G005082P01LogValue : QI := ⟨((1552609394289 : Rat) / 1099511627776), ((1552609394291 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082P01LogValue_exact : logI q11EdgeS002G005082P01LogArgument = q11EdgeS002G005082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082P01LogArgument q11EdgeS002G005082P01LogK q11EdgeS002G005082P01LogPositive q11EdgeS002G005082P01LogValue q11EdgeS002G005082P01LogK_exact q11EdgeS002G005082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P01LogArgument = N3.frac (41400052403425136627947295644307369504449) (10086441826195645596263098569012006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10086441826195645596263098569012006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10086441826195645596263098569012006249999 rfl
  have hInt7 : (0 : Int) * 10086441826195645596263098569012006250000 < (41400052403425136627947295644307369504449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41400052403425136627947295644307369504448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P01LogPositive.lo = N3.frac (1552609394289) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082P01LogPositive.hi = N3.frac (1552609394291) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082P01LogValue.lo = N3.frac (1552609394289) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082P01LogValue.hi = N3.frac (1552609394291) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1552609394289 : Int) * 1099511627776 = (1552609394289 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082P01LogPositive.lo = q11EdgeS002G005082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1552609394291 : Int) * 1099511627776 = (1552609394291 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082P01LogPositive.hi = q11EdgeS002G005082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082P01AtanMagnitude : Rat := ((202913492204826024607 : Rat) / 15038852505000000000)
def q11EdgeS002G005082P01AtanReduced : Rat := ((15038852505000000000 : Rat) / 202913492204826024607)
def q11EdgeS002G005082P01AtanRatio : Rat := ((15038852505000000000 : Rat) / 202913492204826024607)
def q11EdgeS002G005082P01AtanDown : Rat := ((20372466387 : Rat) / 274877906944)
def q11EdgeS002G005082P01AtanUp : Rat := ((81489865549 : Rat) / 1099511627776)
def q11EdgeS002G005082P01AtanIndex : Nat := 0
theorem q11EdgeS002G005082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082P01AtanArgument = q11EdgeS002G005082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082P01AtanArgument = N3.frac (202913492204826024607) (15038852505000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15038852505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038852504999999999 rfl
  have hInt5 : (0 : Int) * 15038852505000000000 ≤ (202913492204826024607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202913492204826024607 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082P01AtanMagnitude = N3.frac (202913492204826024607) (15038852505000000000) := rfl
  have hInt8 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202913492204826024607 : Int) * 15038852505000000000 = (202913492204826024607 : Int) * 15038852505000000000 := rfl
  have hBridge11 : q11EdgeS002G005082P01AtanArgument = q11EdgeS002G005082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082P01AtanMagnitude = q11EdgeS002G005082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G005082P01AtanMagnitude = N3.frac (202913492204826024607) (15038852505000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15038852505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038852504999999999 rfl
  have hInt5 : (1 : Int) * 15038852505000000000 < (202913492204826024607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187874639699826024606 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15038852505000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15038852505000000000 * (202913492204826024607 : Int) = (15038852505000000000 : Int) * 1 * (202913492204826024607 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082P01AtanMagnitude) = N3.frac (15038852505000000000) (202913492204826024607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082P01AtanReduced = N3.frac (15038852505000000000) (202913492204826024607) := rfl
  have hInt14 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15038852505000000000 : Int) * 202913492204826024607 = (15038852505000000000 : Int) * 202913492204826024607 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082P01AtanMagnitude) = q11EdgeS002G005082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082P01AtanIndex_exact : atIdx q11EdgeS002G005082P01AtanReduced = q11EdgeS002G005082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G005082P01AtanReduced = N3.frac (15038852505000000000) (202913492204826024607) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (202913492204826024607 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202913492204826024606 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15038852505000000000 : Int) * 8 < (1 : Int) * 202913492204826024607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82602672164826024606 rfl
  have hBridge13 : q11EdgeS002G005082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G005082P01AtanIndex]
theorem q11EdgeS002G005082P01AtanRatio_exact : (q11EdgeS002G005082P01AtanReduced - (q11EdgeS002G005082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082P01AtanReduced * ((q11EdgeS002G005082P01AtanIndex : Rat) / 4)) = q11EdgeS002G005082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G005082P01AtanReduced = N3.frac (15038852505000000000) (202913492204826024607) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G005082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G005082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G005082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15038852505000000000 : Int) * 1 - (0 : Int) * 202913492204826024607) * (202913492204826024607 : Int) = (15038852505000000000 : Int) * 202913492204826024607 * 1 := rfl
  have hBridge16 : (q11EdgeS002G005082P01AtanReduced - ((q11EdgeS002G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (15038852505000000000) (202913492204826024607) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15038852505000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 202913492204826024607 * 1 := rfl
  have hBridge22 : (q11EdgeS002G005082P01AtanReduced * ((q11EdgeS002G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082P01AtanReduced * ((q11EdgeS002G005082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15038852505000000000 : Int) * 1 * (202913492204826024607 : Int) = (15038852505000000000 : Int) * 202913492204826024607 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P01AtanReduced - ((q11EdgeS002G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P01AtanReduced * ((q11EdgeS002G005082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15038852505000000000) (202913492204826024607) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082P01AtanRatio = N3.frac (15038852505000000000) (202913492204826024607) := rfl
  have hInt35 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (202913492204826024607 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15038852505000000000 : Int) * 202913492204826024607 = (15038852505000000000 : Int) * 202913492204826024607 := rfl
  have hBridge38 : ((q11EdgeS002G005082P01AtanReduced - ((q11EdgeS002G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082P01AtanReduced * ((q11EdgeS002G005082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082P01AtanDown_exact : rdn q11EdgeS002G005082P01AtanRatio = q11EdgeS002G005082P01AtanDown := by
  have hBridge1 : q11EdgeS002G005082P01AtanRatio = N3.frac (15038852505000000000) (202913492204826024607) := rfl
  have hInt2 : 0 < (202913492204826024607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (81489865548 : Int) * 202913492204826024607 ≤ (15038852505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9306356924230460364 rfl
  have hInt4 : (15038852505000000000 : Int) * 1099511627776 < ((81489865548 : Int)+1) * 202913492204826024607 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193607135280595564242 rfl
  have hBridge5 : (rdn q11EdgeS002G005082P01AtanRatio) = N3.frac (81489865548) 1099511627776 := root129_rdn_cert (81489865548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81489865548 : Int) * 274877906944 = (20372466387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082P01AtanRatio) = q11EdgeS002G005082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082P01AtanUp_exact : rup q11EdgeS002G005082P01AtanRatio = q11EdgeS002G005082P01AtanUp := by
  have hBridge1 : q11EdgeS002G005082P01AtanRatio = N3.frac (15038852505000000000) (202913492204826024607) := rfl
  have hInt2 : 0 < (202913492204826024607 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((81489865549 : Int)-1) * 202913492204826024607 < (15038852505000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9306356924230460363 rfl
  have hInt4 : (15038852505000000000 : Int) * 1099511627776 ≤ (81489865549 : Int) * 202913492204826024607 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193607135280595564243 rfl
  have hBridge5 : (rup q11EdgeS002G005082P01AtanRatio) = N3.frac (81489865549) 1099511627776 := root129_rup_cert (81489865549 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082P01AtanUp = N3.frac (81489865549) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (81489865549 : Int) * 1099511627776 = (81489865549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082P01AtanRatio) = q11EdgeS002G005082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082P01AtanH0 : Rat := ((135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731 : Rat) / (55 * 2 ^ 380))
def q11EdgeS002G005082P01AtanH1 : Rat := ((1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663 : Rat) / (165 * 2 ^ 304))
def q11EdgeS002G005082P01AtanH2 : Rat := ((4726412729092066887568052459039518010512771452879071628211675561908131 : Rat) / (55 * 2 ^ 228))
def q11EdgeS002G005082P01AtanH3 : Rat := ((62531807710237870085802472564621153917030349431 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G005082P01AtanH4 : Rat := ((827401164504852554106575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G005082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082P01AtanP1 : Rat := ((415037386689444833769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G005082P01AtanP2 : Rat := ((172256032350003759672714754478764042745361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G005082P01AtanP3 : Rat := ((71492693508038029093991575736577870558392016757495825040895609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G005082P01AtanP4 : Rat := ((29672140680965541775109556333767711592392686698353846332195028138269854773887020321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G005082P01AtanP5 : Rat := ((12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G005082P01AtanP6 : Rat := ((5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G005082P01AtanH6_exact : hsum (-q11EdgeS002G005082P01AtanDown ^ 2) 6 0 = q11EdgeS002G005082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge8 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (-415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082P01AtanH5_exact : hsum (-q11EdgeS002G005082P01AtanDown ^ 2) 5 1 = q11EdgeS002G005082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge8 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (-415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-415037386689444833769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH6)) = q11EdgeS002G005082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P01AtanDown ^ 2) 5 0 q11EdgeS002G005082P01AtanH6 q11EdgeS002G005082P01AtanH5 q11EdgeS002G005082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eacd43696326914a : q11EdgeS002G005082P01AtanH4 = N3.frac (827401164504852554106575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanH4_exact : hsum (-q11EdgeS002G005082P01AtanDown ^ 2) 4 2 = q11EdgeS002G005082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge8 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (-415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P01AtanH4 = N3.frac (827401164504852554106575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eacd43696326914a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-415037386689444833769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-415037386689444833769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH5) = N3.frac (-415037386689444833769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-415037386689444833769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827401164504852554106575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH5)) = N3.frac (827401164504852554106575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827401164504852554106575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827401164504852554106575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH5)) = q11EdgeS002G005082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P01AtanDown ^ 2) 4 1 q11EdgeS002G005082P01AtanH5 q11EdgeS002G005082P01AtanH4 q11EdgeS002G005082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e9a968f987991e9c : q11EdgeS002G005082P01AtanH3 = N3.frac (62531807710237870085802472564621153917030349431) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanH3_exact : hsum (-q11EdgeS002G005082P01AtanDown ^ 2) 3 3 = q11EdgeS002G005082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge8 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (-415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P01AtanH3 = N3.frac (62531807710237870085802472564621153917030349431) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e9a968f987991e9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P01AtanH4 = N3.frac (827401164504852554106575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eacd43696326914a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-415037386689444833769 : Int) * (827401164504852554106575 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-38155824117766382966015727308090297687214575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH4) = N3.frac (-38155824117766382966015727308090297687214575) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-38155824117766382966015727308090297687214575 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62531807710237870085802472564621153917030349431 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH4)) = N3.frac (62531807710237870085802472564621153917030349431) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62531807710237870085802472564621153917030349431 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62531807710237870085802472564621153917030349431 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH4)) = q11EdgeS002G005082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P01AtanDown ^ 2) 3 2 q11EdgeS002G005082P01AtanH4 q11EdgeS002G005082P01AtanH3 q11EdgeS002G005082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75a7df4e8663d17a : q11EdgeS002G005082P01AtanH2 = N3.frac (4726412729092066887568052459039518010512771452879071628211675561908131) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanH2_exact : hsum (-q11EdgeS002G005082P01AtanDown ^ 2) 2 4 = q11EdgeS002G005082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge8 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (-415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P01AtanH2 = N3.frac (4726412729092066887568052459039518010512771452879071628211675561908131) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_75a7df4e8663d17a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P01AtanH3 = N3.frac (62531807710237870085802472564621153917030349431) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e9a968f987991e9c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-415037386689444833769 : Int) * (62531807710237870085802472564621153917030349431 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-3707576865289143258668439255187397609473193097613825692511968390777 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH3) = N3.frac (-3707576865289143258668439255187397609473193097613825692511968390777) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-3707576865289143258668439255187397609473193097613825692511968390777 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4726412729092066887568052459039518010512771452879071628211675561908131 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH3)) = N3.frac (4726412729092066887568052459039518010512771452879071628211675561908131) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4726412729092066887568052459039518010512771452879071628211675561908131 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4726412729092066887568052459039518010512771452879071628211675561908131 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH3)) = q11EdgeS002G005082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P01AtanDown ^ 2) 2 3 q11EdgeS002G005082P01AtanH3 q11EdgeS002G005082P01AtanH2 q11EdgeS002G005082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d0b2289b0817ef42 : q11EdgeS002G005082P01AtanH1 = N3.frac (1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanH1_exact : hsum (-q11EdgeS002G005082P01AtanDown ^ 2) 1 5 = q11EdgeS002G005082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge8 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (-415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P01AtanH1 = N3.frac (1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0b2289b0817ef42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P01AtanH2 = N3.frac (4726412729092066887568052459039518010512771452879071628211675561908131) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_75a7df4e8663d17a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-415037386689444833769 : Int) * (4726412729092066887568052459039518010512771452879071628211675561908131 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-1961637987498098432685966075306618766080713359578211371461437835065874690910277045744475739 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH2) = N3.frac (-1961637987498098432685966075306618766080713359578211371461437835065874690910277045744475739) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-1961637987498098432685966075306618766080713359578211371461437835065874690910277045744475739 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH2)) = N3.frac (1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH2)) = q11EdgeS002G005082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P01AtanDown ^ 2) 1 4 q11EdgeS002G005082P01AtanH2 q11EdgeS002G005082P01AtanH1 q11EdgeS002G005082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9715772902651164 : q11EdgeS002G005082P01AtanH0 = N3.frac (135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanH0_exact : hsum (-q11EdgeS002G005082P01AtanDown ^ 2) 0 6 = q11EdgeS002G005082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge8 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (-415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082P01AtanH0 = N3.frac (135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9715772902651164
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082P01AtanH1 = N3.frac (1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0b2289b0817ef42
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-415037386689444833769 : Int) * (1786706745211853460618174307574332925427050046347289266445419281926657919719005470304156263663 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-247183366104377137152186118184098570509609475436424592623771641464352397685268633475044904756689661996312390011949 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH1) = N3.frac (-247183366104377137152186118184098570509609475436424592623771641464352397685268633475044904756689661996312390011949) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-247183366104377137152186118184098570509609475436424592623771641464352397685268633475044904756689661996312390011949 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH1)) = N3.frac (135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082P01AtanDown ^ 2)) * q11EdgeS002G005082P01AtanH1)) = q11EdgeS002G005082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082P01AtanDown ^ 2) 0 5 q11EdgeS002G005082P01AtanH1 q11EdgeS002G005082P01AtanH0 q11EdgeS002G005082P01AtanH1_exact hBridge33
theorem q11EdgeS002G005082P01AtanP0_exact : (q11EdgeS002G005082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb75ced98ed3a4d7 : q11EdgeS002G005082P01AtanP1 = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanP1_exact : (q11EdgeS002G005082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G005082P01AtanP1 = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bb75ced98ed3a4d7
  have hBridge2 : q11EdgeS002G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge10 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (415037386689444833769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P01AtanP0 * (q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (415037386689444833769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (415037386689444833769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P01AtanP0 * (q11EdgeS002G005082P01AtanDown ^ 2)) = q11EdgeS002G005082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01AtanDown ^ 2) 0 q11EdgeS002G005082P01AtanP0 q11EdgeS002G005082P01AtanP1 q11EdgeS002G005082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_034fb1780206cc95 : q11EdgeS002G005082P01AtanP2 = N3.frac (172256032350003759672714754478764042745361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanP2_exact : (q11EdgeS002G005082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G005082P01AtanP2 = N3.frac (172256032350003759672714754478764042745361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_034fb1780206cc95
  have hBridge2 : q11EdgeS002G005082P01AtanP1 = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bb75ced98ed3a4d7
  have hBridge3 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge10 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (415037386689444833769 : Int) * (415037386689444833769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (172256032350003759672714754478764042745361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P01AtanP1 * (q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (172256032350003759672714754478764042745361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172256032350003759672714754478764042745361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (172256032350003759672714754478764042745361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P01AtanP1 * (q11EdgeS002G005082P01AtanDown ^ 2)) = q11EdgeS002G005082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01AtanDown ^ 2) 1 q11EdgeS002G005082P01AtanP1 q11EdgeS002G005082P01AtanP2 q11EdgeS002G005082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a3bdc905ad7fc049 : q11EdgeS002G005082P01AtanP3 = N3.frac (71492693508038029093991575736577870558392016757495825040895609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanP3_exact : (q11EdgeS002G005082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G005082P01AtanP3 = N3.frac (71492693508038029093991575736577870558392016757495825040895609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a3bdc905ad7fc049
  have hBridge2 : q11EdgeS002G005082P01AtanP2 = N3.frac (172256032350003759672714754478764042745361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_034fb1780206cc95
  have hBridge3 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge10 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172256032350003759672714754478764042745361 : Int) * (415037386689444833769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (71492693508038029093991575736577870558392016757495825040895609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P01AtanP2 * (q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (71492693508038029093991575736577870558392016757495825040895609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71492693508038029093991575736577870558392016757495825040895609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (71492693508038029093991575736577870558392016757495825040895609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P01AtanP2 * (q11EdgeS002G005082P01AtanDown ^ 2)) = q11EdgeS002G005082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01AtanDown ^ 2) 2 q11EdgeS002G005082P01AtanP2 q11EdgeS002G005082P01AtanP3 q11EdgeS002G005082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e855d49b09b306c6 : q11EdgeS002G005082P01AtanP4 = N3.frac (29672140680965541775109556333767711592392686698353846332195028138269854773887020321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanP4_exact : (q11EdgeS002G005082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G005082P01AtanP4 = N3.frac (29672140680965541775109556333767711592392686698353846332195028138269854773887020321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e855d49b09b306c6
  have hBridge2 : q11EdgeS002G005082P01AtanP3 = N3.frac (71492693508038029093991575736577870558392016757495825040895609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a3bdc905ad7fc049
  have hBridge3 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge10 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71492693508038029093991575736577870558392016757495825040895609 : Int) * (415037386689444833769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (29672140680965541775109556333767711592392686698353846332195028138269854773887020321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P01AtanP3 * (q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (29672140680965541775109556333767711592392686698353846332195028138269854773887020321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29672140680965541775109556333767711592392686698353846332195028138269854773887020321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (29672140680965541775109556333767711592392686698353846332195028138269854773887020321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P01AtanP3 * (q11EdgeS002G005082P01AtanDown ^ 2)) = q11EdgeS002G005082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01AtanDown ^ 2) 3 q11EdgeS002G005082P01AtanP3 q11EdgeS002G005082P01AtanP4 q11EdgeS002G005082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9272202f68c8f5d4 : q11EdgeS002G005082P01AtanP5 = N3.frac (12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanP5_exact : (q11EdgeS002G005082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G005082P01AtanP5 = N3.frac (12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9272202f68c8f5d4
  have hBridge2 : q11EdgeS002G005082P01AtanP4 = N3.frac (29672140680965541775109556333767711592392686698353846332195028138269854773887020321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e855d49b09b306c6
  have hBridge3 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge10 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29672140680965541775109556333767711592392686698353846332195028138269854773887020321 : Int) * (415037386689444833769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P01AtanP4 * (q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P01AtanP4 * (q11EdgeS002G005082P01AtanDown ^ 2)) = q11EdgeS002G005082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01AtanDown ^ 2) 4 q11EdgeS002G005082P01AtanP4 q11EdgeS002G005082P01AtanP5 q11EdgeS002G005082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_138187fde49dde8b : q11EdgeS002G005082P01AtanP6 = N3.frac (5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanP6_exact : (q11EdgeS002G005082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G005082P01AtanP6 = N3.frac (5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_138187fde49dde8b
  have hBridge2 : q11EdgeS002G005082P01AtanP5 = N3.frac (12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9272202f68c8f5d4
  have hBridge3 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20372466387 : Int) * (20372466387 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (415037386689444833769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082P01AtanDown ^ 2) = (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanDown) := pow_two q11EdgeS002G005082P01AtanDown
  have hBridge10 : (q11EdgeS002G005082P01AtanDown ^ 2) = N3.frac (415037386689444833769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12315047725709502513773940535944127798806379173078461050477777151145938615631427545203028713198570019849 : Int) * (415037386689444833769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082P01AtanP5 * (q11EdgeS002G005082P01AtanDown ^ 2)) = N3.frac (5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082P01AtanP5 * (q11EdgeS002G005082P01AtanDown ^ 2)) = q11EdgeS002G005082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082P01AtanDown ^ 2) 5 q11EdgeS002G005082P01AtanP5 q11EdgeS002G005082P01AtanP6 q11EdgeS002G005082P01AtanP5_exact hBridge19
def q11EdgeS002G005082P01AtanSeries : QI := ⟨((208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Rat) / (55 * 2 ^ 494)), ((208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Rat) / (55 * 2 ^ 494))⟩
def q11EdgeS002G005082P01AtanShifted : QI := ⟨((208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Rat) / (55 * 2 ^ 494)), ((208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Rat) / (55 * 2 ^ 494))⟩
def q11EdgeS002G005082P01AtanPositive : QI := ⟨((80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827 : Rat) / (1049041748046875 * 2 ^ 494)), ((80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389 : Rat) / (1049041748046875 * 2 ^ 494))⟩
def q11EdgeS002G005082P01AtanValue : QI := ⟨((1645767678035 : Rat) / 1099511627776), ((1645767678037 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_00228b4e7e871b64 : q11EdgeS002G005082P01AtanSeries.lo = N3.frac (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d254cfeb79d27406 : q11EdgeS002G005082P01AtanSeries.hi = N3.frac (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanSeries_exact : atser q11EdgeS002G005082P01AtanRatio = q11EdgeS002G005082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082P01AtanRatio q11EdgeS002G005082P01AtanDown q11EdgeS002G005082P01AtanUp q11EdgeS002G005082P01AtanH0 q11EdgeS002G005082P01AtanP6 q11EdgeS002G005082P01AtanSeries
    q11EdgeS002G005082P01AtanDown_exact q11EdgeS002G005082P01AtanUp_exact q11EdgeS002G005082P01AtanH0_exact q11EdgeS002G005082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P01AtanDown = N3.frac (20372466387) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G005082P01AtanUp = N3.frac (81489865549) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082P01AtanH0 = N3.frac (135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9715772902651164
  have hBridge7 : q11EdgeS002G005082P01AtanP6 = N3.frac (5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_138187fde49dde8b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (20372466387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20372466387 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G005082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (20372466387 : Int) * (135197212934001645155057014226059573884451994266788548328448486935630316191836392843261495346410207853276471326667731 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (2754300676114030165324100425388979488420541275115266411257841835957137249276368757002672173396098880604558339920507646515057897 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanH0) = N3.frac (2754300676114030165324100425388979488420541275115266411257841835957137249276368757002672173396098880604558339920507646515057897) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20372466387 : Int) * (5111205225034262950786254743150251909314623491839082012892973938843129453548564464522949425283548064502619158337300835480881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (104127856644069292888212409976447825513094739295052267120598412197548648458307807425596441156690050888178516676688892079141265153646947 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanP6) = N3.frac (104127856644069292888212409976447825513094739295052267120598412197548648458307807425596441156690050888178516676688892079141265153646947) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (104127856644069292888212409976447825513094739295052267120598412197548648458307807425596441156690050888178516676688892079141265153646947 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (8009835126466868683708646921265217347161133791927097470815262476734511419869831340430495473591542376013732052052991698395481934895919 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanP6) / (13 : Rat)) = N3.frac (8009835126466868683708646921265217347161133791927097470815262476734511419869831340430495473591542376013732052052991698395481934895919) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((2754300676114030165324100425388979488420541275115266411257841835957137249276368757002672173396098880604558339920507646515057897 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (8009835126466868683708646921265217347161133791927097470815262476734511419869831340430495473591542376013732052052991698395481934895919 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanH0) - ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanP6) / (13 : Rat))) = N3.frac (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((2754300676114030165324100425388979488420541275115266411257841835957137249276368757002672173396098880604558339920507646515057897 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (8009835126466868683708646921265217347161133791927097470815262476734511419869831340430495473591542376013732052052991698395481934895919 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (208109075146018015944542732664112421125005226531477568450167578886866882331326079159484431802744782909263357581714926859571381330360978287800456992537 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanH0) + ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanP6) / (13 : Rat))) = N3.frac (208109075146018015944542732664112421125005226531477568450167578886866882331326079159484431802744782909263357581714926859571381330360978287800456992537) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((81489865549 : Int) * 274877906944 - (20372466387 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G005082P01AtanUp - q11EdgeS002G005082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((208109075146018015944542732664112421125005226531477568450167578886866882331326079159484431802744782909263357581714926859571381330360978287800456992537 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 494 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Int) * ((55 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanH0) + ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P01AtanUp - q11EdgeS002G005082P01AtanDown)) = N3.frac (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G005082P01AtanSeries.lo = N3.frac (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00228b4e7e871b64
  have hBridge52 : q11EdgeS002G005082P01AtanSeries.hi = N3.frac (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d254cfeb79d27406
  have hInt53 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanH0) - ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanP6) / (13 : Rat))) = q11EdgeS002G005082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanH0) + ((q11EdgeS002G005082P01AtanDown * q11EdgeS002G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G005082P01AtanUp - q11EdgeS002G005082P01AtanDown)) = q11EdgeS002G005082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f591671fafff421e : q11EdgeS002G005082P01AtanShifted.lo = N3.frac (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a1f6f870dc97c3a8 : q11EdgeS002G005082P01AtanShifted.hi = N3.frac (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanShifted_exact : atanS q11EdgeS002G005082P01AtanReduced = q11EdgeS002G005082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082P01AtanReduced q11EdgeS002G005082P01AtanRatio q11EdgeS002G005082P01AtanIndex q11EdgeS002G005082P01AtanSeries q11EdgeS002G005082P01AtanShifted
    q11EdgeS002G005082P01AtanIndex_exact q11EdgeS002G005082P01AtanRatio_exact q11EdgeS002G005082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P01AtanSeries.lo = N3.frac (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00228b4e7e871b64
  have hBridge5 : q11EdgeS002G005082P01AtanSeries.hi = N3.frac (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d254cfeb79d27406
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 494 : Nat) : Int) + (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Int) * 1) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Int) * 1 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G005082P01AtanSeries.lo) = N3.frac (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 494 : Nat) : Int) + (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Int) * 1) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Int) * 1 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G005082P01AtanSeries.hi) = N3.frac (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G005082P01AtanShifted.lo = N3.frac (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f591671fafff421e
  have hBridge17 : q11EdgeS002G005082P01AtanShifted.hi = N3.frac (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1f6f870dc97c3a8
  have hInt18 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G005082P01AtanSeries.lo) = q11EdgeS002G005082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G005082P01AtanSeries.hi) = q11EdgeS002G005082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G005082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dd8a631c43891371 : q11EdgeS002G005082P01AtanPositive.lo = N3.frac (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd71d7ff75224e72 : q11EdgeS002G005082P01AtanPositive.hi = N3.frac (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082P01AtanPositive_exact : atanP q11EdgeS002G005082P01AtanMagnitude = q11EdgeS002G005082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082P01AtanMagnitude q11EdgeS002G005082P01AtanReduced q11EdgeS002G005082P01AtanShifted q11EdgeS002G005082P01AtanPositive
    q11EdgeS002G005082P01AtanReduced_exact q11EdgeS002G005082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P01AtanMagnitude = N3.frac (202913492204826024607) (15038852505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15038852505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038852504999999999 rfl
  have hInt7 : (1 : Int) * 15038852505000000000 < (202913492204826024607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187874639699826024606 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082P01AtanShifted.lo = N3.frac (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f591671fafff421e
  have hBridge24 : q11EdgeS002G005082P01AtanShifted.hi = N3.frac (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a1f6f870dc97c3a8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 494 : Nat) : Int) - (208109075148576488254063268918846040928771002492402386039786938459057727832441929453643592492852975407775805332488810935625438276687020085533180581657 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827 : Int) * 100000000000000000000 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P01AtanShifted.hi) = N3.frac (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 494 : Nat) : Int) - (208109075146017134862678821308557213173843887357569380725450466906145092652453638363228246121297335554761262512053565349045655501274154784787618441447 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389 : Int) * 200000000000000000000 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P01AtanShifted.lo) = N3.frac (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082P01AtanPositive.lo = N3.frac (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd8a631c43891371
  have hBridge46 : q11EdgeS002G005082P01AtanPositive.hi = N3.frac (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd71d7ff75224e72
  have hInt47 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082P01AtanShifted.hi) = q11EdgeS002G005082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082P01AtanShifted.lo) = q11EdgeS002G005082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082P01AtanValue_exact : atanI q11EdgeS002G005082P01AtanArgument = q11EdgeS002G005082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082P01AtanArgument q11EdgeS002G005082P01AtanMagnitude q11EdgeS002G005082P01AtanPositive q11EdgeS002G005082P01AtanValue
    q11EdgeS002G005082P01AtanMagnitude_exact q11EdgeS002G005082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P01AtanArgument = N3.frac (202913492204826024607) (15038852505000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15038852505000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15038852504999999999 rfl
  have hInt7 : (0 : Int) * 15038852505000000000 ≤ (202913492204826024607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202913492204826024607 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082P01AtanPositive.lo = N3.frac (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dd8a631c43891371
  have hBridge10 : q11EdgeS002G005082P01AtanPositive.hi = N3.frac (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd71d7ff75224e72
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1645767678035 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) ≤ (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41748478617858460653924825862317568935510838113035873506611514165671484119833035625823845778569193039602934015569157688545482631957125971415436870831971890471370752 rfl
  have hInt13 : (80311794894379568075014669370812720026860695354186535941308653507643203624650577759365705391751356015672901919644538819899252330677010822815674756770465883956450827 : Int) * 1099511627776 < ((1645767678035 : Int)+1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11906574590697655822946376524752476944543192464018318148780246077889592641131685969993915367834575214706591363080018642470029450030641432286425529168028109528629247 rfl
  have hBridge14 : (rdn q11EdgeS002G005082P01AtanPositive.lo) = N3.frac (1645767678035) 1099511627776 := root129_rdn_cert (1645767678035 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1645767678037 : Int)-1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) < (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41766956538760889383915116704885166608438489950241329805590795161856805489214367429630650412098204394579445569970328307859076580643515324233218209653512168605220863 rfl
  have hInt17 : (80311794894428383867202356250516099893511086734751971263526925818749006717555609129294130632801732446776199992428926694728306190316626358186755013030967770291366389 : Int) * 1099511627776 ≤ (1645767678037 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11888096669795227092956085682184879271615540626812861849800965081704271271750354166187110734305563859730079808678848023156435501344252079468644190346487831394779136 rfl
  have hBridge18 : (rup q11EdgeS002G005082P01AtanPositive.hi) = N3.frac (1645767678037) 1099511627776 := root129_rup_cert (1645767678037 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082P01AtanValue.lo = N3.frac (1645767678035) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G005082P01AtanValue.hi = N3.frac (1645767678037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1645767678035 : Int) * 1099511627776 = (1645767678035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082P01AtanPositive.lo) = q11EdgeS002G005082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1645767678037 : Int) * 1099511627776 = (1645767678037 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082P01AtanPositive.hi) = q11EdgeS002G005082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082P01 : EV := ⟨⟨((-406572434291 : Rat) / 1099511627776), ((-25410777143 : Rat) / 68719476736)⟩, ⟨((1552609394289 : Rat) / 2199023255552), ((1552609394291 : Rat) / 2199023255552)⟩, ⟨((1645767678035 : Rat) / 1099511627776), ((1645767678037 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G005082P01AtU_exact : edge q11EdgeS002G005082P01U q11EdgeS002G005082Y = q11EdgeS002G005082P01 := by
  refine q11Edge082_exact q11EdgeS002G005082P01U q11EdgeS002G005082Y q11EdgeS002G005082P01LogArgument q11EdgeS002G005082P01AtanArgument q11EdgeS002G005082P01LogValue q11EdgeS002G005082P01AtanValue q11EdgeS002G005082P01
    q11EdgeS002G005082P01LogArgument_exact q11EdgeS002G005082P01AtanArgument_exact q11EdgeS002G005082P01LogValue_exact q11EdgeS002G005082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082P01U = N3.frac (202913492204826024607) (100431279122570402500) := rfl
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
  have hInt17 : 0 < (100431279122570402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100431279122570402499 rfl
  have hInt18 : (0 : Int) * 100431279122570402500 ≤ (202913492204826024607 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202913492204826024607 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082P01LogValue.lo = N3.frac (1552609394289) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082P01LogValue.hi = N3.frac (1552609394291) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1552609394289 : Int) * (2199023255552 : Int) = (1552609394289 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.lo) = N3.frac (1552609394289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1552609394291 : Int) * (2199023255552 : Int) = (1552609394291 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.hi) = N3.frac (1552609394291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082P01AtanValue.lo = N3.frac (1645767678035) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G005082P01AtanValue.hi = N3.frac (1645767678037) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1552609394289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646413861263 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.lo) - (1 : Rat)) = N3.frac (-646413861263) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (202913492204826024607 : Int) * (-646413861263 : Int) * (220850718375366376547868999680000 : Int) = (-131166093998481241849361122098641 : Int) * 100431279122570402500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.lo) - (1 : Rat))) = N3.frac (-131166093998481241849361122098641) (220850718375366376547868999680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (26544557497039227950465024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (1645767678035 : Int) * (26544557497039227950465024 : Int) = (5949629174871320487421875 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082P01AtanValue.lo) = N3.frac (5949629174871320487421875) (26544557497039227950465024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (26544557497039227950465024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-131166093998481241849361122098641 : Int) * 26544557497039227950465024 + (5949629174871320487421875 : Int) * 220850718375366376547868999680000) * (220850718375366376547868999680000 : Int) = (-81665179263551855394011122098641 : Int) * 220850718375366376547868999680000 * 26544557497039227950465024 := rfl
  have hBridge57 : ((q11EdgeS002G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P01AtanValue.lo)) = N3.frac (-81665179263551855394011122098641) (220850718375366376547868999680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1552609394291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646413861261 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.hi) - (1 : Rat)) = N3.frac (-646413861261) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100431279122570402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (202913492204826024607 : Int) * (-646413861261 : Int) * (220850718375366376547868999680000 : Int) = (-131166093998075414864951470049427 : Int) * 100431279122570402500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.hi) - (1 : Rat))) = N3.frac (-131166093998075414864951470049427) (220850718375366376547868999680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (1645767678037 : Int) * (345079247461509963356045312 : Int) = (77345179273421159164640625 : Int) * 40172511649028161 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082P01AtanValue.hi) = N3.frac (77345179273421159164640625) (345079247461509963356045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (345079247461509963356045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (220850718375366376547868999680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-131166093998075414864951470049427 : Int) * 345079247461509963356045312 + (77345179273421159164640625 : Int) * 220850718375366376547868999680000) * (220850718375366376547868999680000 : Int) = (-81665179263085872999581470049427 : Int) * 220850718375366376547868999680000 * 345079247461509963356045312 := rfl
  have hBridge77 : ((q11EdgeS002G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P01AtanValue.hi)) = N3.frac (-81665179263085872999581470049427) (220850718375366376547868999680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220850718375366376547868999680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-406572434291 : Int) * 220850718375366376547868999680000 ≤ (-81665179263551855394011122098641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102050970405097587947648879427584 rfl
  have hInt80 : (-81665179263551855394011122098641 : Int) * 1099511627776 < ((-406572434291 : Int)+1) * 220850718375366376547868999680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118799747970268788600220120252415 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P01AtanValue.lo))) = N3.frac (-406572434291) 1099511627776 := root129_rdn_cert (-406572434291 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (220850718375366376547868999680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-406572434288 : Int)-1) * 220850718375366376547868999680000 < (-81665179263085872999581470049427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172702594668669634604490081435647 rfl
  have hInt84 : (-81665179263085872999581470049427 : Int) * 1099511627776 ≤ (-406572434288 : Int) * 220850718375366376547868999680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48148123706696741943378918244352 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P01AtanValue.hi))) = N3.frac (-406572434288) 1099511627776 := root129_rup_cert (-406572434288 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082P01.g.lo = N3.frac (-406572434291) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-406572434291 : Int) * 1099511627776 = (-406572434291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P01AtanValue.lo))) = q11EdgeS002G005082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082P01.g.hi = N3.frac (-25410777143) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-406572434288 : Int) * 68719476736 = (-25410777143 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082P01AtanValue.hi))) = q11EdgeS002G005082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082P01.l.lo = N3.frac (1552609394289) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1552609394289 : Int) * 2199023255552 = (1552609394289 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.lo) = q11EdgeS002G005082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082P01.l.hi = N3.frac (1552609394291) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1552609394291 : Int) * 2199023255552 = (1552609394291 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082P01LogValue.hi) = q11EdgeS002G005082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082P01.a.lo = N3.frac (1645767678035) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1645767678035 : Int) * 1099511627776 = (1645767678035 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G005082P01AtanValue.lo = q11EdgeS002G005082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082P01.a.hi = N3.frac (1645767678037) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1645767678037 : Int) * 1099511627776 = (1645767678037 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G005082P01AtanValue.hi = q11EdgeS002G005082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082P01_exact : edge (q11EdgeS002G005082X - pinnedEdge 1) q11EdgeS002G005082Y = q11EdgeS002G005082P01 := by
  rw [q11EdgeS002G005082P01U_exact]
  exact q11EdgeS002G005082P01AtU_exact

end Li2Lean.P0.Q11Data
end
