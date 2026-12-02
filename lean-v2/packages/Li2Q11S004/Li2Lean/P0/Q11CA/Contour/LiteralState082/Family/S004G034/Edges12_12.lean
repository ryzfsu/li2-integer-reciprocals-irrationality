/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G034.Coordinates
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
def q11EdgeS004G034082F03U : Rat := ((1402497780746347167789 : Rat) / 266039101064644805000)
def q11EdgeS004G034082F03LogArgument : Rat := ((2036263154977049656803854111706661719148521 : Rat) / 70776803295284292617219560813488025000000)
def q11EdgeS004G034082F03AtanArgument : Rat := ((467499260248782389263 : Rat) / 87726297830000000000)
theorem q11EdgeS004G034082F03U_exact : q11EdgeS004G034082X + frequencyEdge 3 = q11EdgeS004G034082F03U := by
  have hBridge1 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((471360927020090350289 : Int) * 2 + (7 : Int) * 266039101064644805000) * (266039101064644805000 : Int) = (1402497780746347167789 : Int) * 266039101064644805000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G034082X + frequencyEdge 3) = N3.frac (1402497780746347167789) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082F03U = N3.frac (1402497780746347167789) (266039101064644805000) := rfl
  have hInt9 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1402497780746347167789 : Int) * 266039101064644805000 = (1402497780746347167789 : Int) * 266039101064644805000 := rfl
  have hBridge12 : (q11EdgeS004G034082X + frequencyEdge 3) = q11EdgeS004G034082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G034082F03LogArgument_exact : q11EdgeS004G034082F03U ^ 2 + q11EdgeS004G034082Y ^ 2 = q11EdgeS004G034082F03LogArgument := by
  have hBridge1 : q11EdgeS004G034082F03U = N3.frac (1402497780746347167789) (266039101064644805000) := rfl
  have hInt2 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1402497780746347167789 : Int) * (1402497780746347167789 : Int) * (70776803295284292617219560813488025000000 : Int) = (1967000024998428892423754111706661719148521 : Int) * 266039101064644805000 * 266039101064644805000 := rfl
  have hBridge6 : (q11EdgeS004G034082F03U * q11EdgeS004G034082F03U) = N3.frac (1967000024998428892423754111706661719148521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03U ^ 2) = (q11EdgeS004G034082F03U * q11EdgeS004G034082F03U) := pow_two q11EdgeS004G034082F03U
  have hBridge8 : (q11EdgeS004G034082F03U ^ 2) = N3.frac (1967000024998428892423754111706661719148521) (70776803295284292617219560813488025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt10 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52635778698000000 : Int) * (52635778698000000 : Int) * (2831072131811371704688782432539521 : Int) = (2770525199144830575204000000000000 : Int) * 53207820212928961 * 53207820212928961 := rfl
  have hBridge14 : (q11EdgeS004G034082Y * q11EdgeS004G034082Y) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G034082Y ^ 2) = (q11EdgeS004G034082Y * q11EdgeS004G034082Y) := pow_two q11EdgeS004G034082Y
  have hBridge16 : (q11EdgeS004G034082Y ^ 2) = N3.frac (2770525199144830575204000000000000) (2831072131811371704688782432539521) := hBridge15.trans hBridge14
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2831072131811371704688782432539521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1967000024998428892423754111706661719148521 : Int) * 2831072131811371704688782432539521 + (2770525199144830575204000000000000 : Int) * 70776803295284292617219560813488025000000) * (70776803295284292617219560813488025000000 : Int) = (2036263154977049656803854111706661719148521 : Int) * 70776803295284292617219560813488025000000 * 2831072131811371704688782432539521 := rfl
  have hBridge21 : ((q11EdgeS004G034082F03U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = N3.frac (2036263154977049656803854111706661719148521) (70776803295284292617219560813488025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G034082F03LogArgument = N3.frac (2036263154977049656803854111706661719148521) (70776803295284292617219560813488025000000) := rfl
  have hInt23 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2036263154977049656803854111706661719148521 : Int) * 70776803295284292617219560813488025000000 = (2036263154977049656803854111706661719148521 : Int) * 70776803295284292617219560813488025000000 := rfl
  have hBridge26 : ((q11EdgeS004G034082F03U ^ 2) + (q11EdgeS004G034082Y ^ 2)) = q11EdgeS004G034082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G034082F03AtanArgument_exact : q11EdgeS004G034082F03U / q11EdgeS004G034082Y = q11EdgeS004G034082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G034082F03U = N3.frac (1402497780746347167789) (266039101064644805000) := rfl
  have hBridge2 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
  have hInt3 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52635778698000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1402497780746347167789 : Int) * 53207820212928961 * (87726297830000000000 : Int) = (467499260248782389263 : Int) * 266039101064644805000 * (52635778698000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G034082F03U / q11EdgeS004G034082Y) = N3.frac (467499260248782389263) (87726297830000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G034082F03AtanArgument = N3.frac (467499260248782389263) (87726297830000000000) := rfl
  have hInt10 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (467499260248782389263 : Int) * 87726297830000000000 = (467499260248782389263 : Int) * 87726297830000000000 := rfl
  have hBridge13 : (q11EdgeS004G034082F03U / q11EdgeS004G034082Y) = q11EdgeS004G034082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G034082F03LogK : Int := 5
def q11EdgeS004G034082F03LogDown : Rat := ((7722943155 : Rat) / 8589934592)
def q11EdgeS004G034082F03LogUp : Rat := ((988536723841 : Rat) / 1099511627776)
def q11EdgeS004G034082F03LogY : Rat := ((-866991437 : Rat) / 16312877747)
theorem q11EdgeS004G034082F03LogK_exact : logRed q11EdgeS004G034082F03LogArgument = q11EdgeS004G034082F03LogK := by
  have hBridge1 : q11EdgeS004G034082F03LogArgument = N3.frac (2036263154977049656803854111706661719148521) (70776803295284292617219560813488025000000) := rfl
  have hInt2 : (70776803295284292617219560813488025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8184778505992252377121806078190443793881 : Int) * 2036263154977049656803854111706661719148521 + (-235477757223185734831221108946640965007846 : Int) * 70776803295284292617219560813488025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G034082F03LogArgument.num = (2036263154977049656803854111706661719148521 : Int) ∧ q11EdgeS004G034082F03LogArgument.den = (70776803295284292617219560813488025000000 : Nat) := N3.canonical hInt2 (8184778505992252377121806078190443793881) (-235477757223185734831221108946640965007846) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2036263154977049656803854111706661719148521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2036263154977049656803854111706661719148521 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2036263154977049656803854111706661719148521 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 135 ≤ 70776803295284292617219560813488025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (70776803295284292617219560813488025000000 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 70776803295284292617219560813488025000000 = 135 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2264857705449097363751025946031616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2036263154977049656803854111706661719148521 : Int) * 1 * (2264857705449097363751025946031616800000000 : Int) = (2036263154977049656803854111706661719148521 : Int) * 70776803295284292617219560813488025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G034082F03LogArgument / pow2z (5 : Int)) = N3.frac (2036263154977049656803854111706661719148521) (2264857705449097363751025946031616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2264857705449097363751025946031616800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2264857705449097363751025946031616799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2036263154977049656803854111706661719148521 : Int) * 3 ≤ (4 : Int) * 2264857705449097363751025946031616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2950641356865240484592541449006482042554437 rfl
  have hBridge42 : (q11EdgeS004G034082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2264857705449097363751025946031616800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2264857705449097363751025946031616799999999 rfl
  have hInt45 : (2 : Int) * 2264857705449097363751025946031616800000000 ≤ (2036263154977049656803854111706661719148521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1579074054032954242909510443056751557445563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G034082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 135 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G034082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G034082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2036263154977049656803854111706661719148521 : Int) - (Nat.log2 70776803295284292617219560813488025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G034082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G034082F03LogDown_exact : rdn (q11EdgeS004G034082F03LogArgument / pow2z q11EdgeS004G034082F03LogK) = q11EdgeS004G034082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogArgument = N3.frac (2036263154977049656803854111706661719148521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2264857705449097363751025946031616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2036263154977049656803854111706661719148521 : Int) * 1 * (2264857705449097363751025946031616800000000 : Int) = (2036263154977049656803854111706661719148521 : Int) * 70776803295284292617219560813488025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F03LogArgument / pow2z q11EdgeS004G034082F03LogK) = N3.frac (2036263154977049656803854111706661719148521) (2264857705449097363751025946031616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2264857705449097363751025946031616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (988536723840 : Int) * 2264857705449097363751025946031616800000000 ≤ (2036263154977049656803854111706661719148521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 678800226767825784091043713672361412919296 rfl
  have hInt18 : (2036263154977049656803854111706661719148521 : Int) * 1099511627776 < ((988536723840 : Int)+1) * 2264857705449097363751025946031616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1586057478681271579659982232359255387080703 rfl
  have hBridge19 : (rdn (q11EdgeS004G034082F03LogArgument / pow2z q11EdgeS004G034082F03LogK)) = N3.frac (988536723840) 1099511627776 := root129_rdn_cert (988536723840 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F03LogDown = N3.frac (7722943155) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988536723840 : Int) * 8589934592 = (7722943155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G034082F03LogArgument / pow2z q11EdgeS004G034082F03LogK)) = q11EdgeS004G034082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F03LogUp_exact : rup (q11EdgeS004G034082F03LogArgument / pow2z q11EdgeS004G034082F03LogK) = q11EdgeS004G034082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G034082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G034082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G034082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogArgument = N3.frac (2036263154977049656803854111706661719148521) (70776803295284292617219560813488025000000) := rfl
  have hInt10 : (70776803295284292617219560813488025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2264857705449097363751025946031616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2036263154977049656803854111706661719148521 : Int) * 1 * (2264857705449097363751025946031616800000000 : Int) = (2036263154977049656803854111706661719148521 : Int) * 70776803295284292617219560813488025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F03LogArgument / pow2z q11EdgeS004G034082F03LogK) = N3.frac (2036263154977049656803854111706661719148521) (2264857705449097363751025946031616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2264857705449097363751025946031616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((988536723841 : Int)-1) * 2264857705449097363751025946031616800000000 < (2036263154977049656803854111706661719148521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 678800226767825784091043713672361412919295 rfl
  have hInt18 : (2036263154977049656803854111706661719148521 : Int) * 1099511627776 ≤ (988536723841 : Int) * 2264857705449097363751025946031616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1586057478681271579659982232359255387080704 rfl
  have hBridge19 : (rup (q11EdgeS004G034082F03LogArgument / pow2z q11EdgeS004G034082F03LogK)) = N3.frac (988536723841) 1099511627776 := root129_rup_cert (988536723841 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G034082F03LogUp = N3.frac (988536723841) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (988536723841 : Int) * 1099511627776 = (988536723841 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G034082F03LogArgument / pow2z q11EdgeS004G034082F03LogK)) = q11EdgeS004G034082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G034082F03LogY_exact : logCoordinate q11EdgeS004G034082F03LogDown = q11EdgeS004G034082F03LogY := by
  have hBridge1 : q11EdgeS004G034082F03LogDown = N3.frac (7722943155) (8589934592) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((7722943155 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-866991437 : Int) * 8589934592 * 1 := rfl
  have hBridge7 : (q11EdgeS004G034082F03LogDown - (1 : Rat)) = N3.frac (-866991437) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((7722943155 : Int) * 1 + (1 : Int) * 8589934592) * (8589934592 : Int) = (16312877747 : Int) * 8589934592 * 1 := rfl
  have hBridge13 : (q11EdgeS004G034082F03LogDown + (1 : Rat)) = N3.frac (16312877747) (8589934592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-866991437 : Int) * 8589934592 * (16312877747 : Int) = (-866991437 : Int) * 8589934592 * (16312877747 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G034082F03LogDown - (1 : Rat)) / (q11EdgeS004G034082F03LogDown + (1 : Rat))) = N3.frac (-866991437) (16312877747) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G034082F03LogDown = ((q11EdgeS004G034082F03LogDown - (1 : Rat)) / (q11EdgeS004G034082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G034082F03LogDown = N3.frac (-866991437) (16312877747) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt23 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-866991437 : Int) * 16312877747 = (-866991437 : Int) * 16312877747 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G034082F03LogDown = q11EdgeS004G034082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G034082F03LogH0 : Rat := ((4628267678880097186738280707662146061928597799495021077797552782655010800472971297672263323924680815919052 : Rat) / 4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785)
def q11EdgeS004G034082F03LogH1 : Rat := ((5801810548046849779091633099567693935354997758302982907670721628721809643135011237443 : Rat) / 17375923297223139910141389066428054112349846537115453398357750586634281280704578973865)
def q11EdgeS004G034082F03LogH2 : Rat := ((13085611119089926578101245501332847141001829292637234578115961952 : Rat) / 65296022613850139385692401042276252288370502875927029846275545985)
def q11EdgeS004G034082F03LogH3 : Rat := ((7026075395984700133441751161949397695242079 : Rat) / 49074463512045928341126868712557242575360133)
def q11EdgeS004G034082F03LogH4 : Rat := ((2933974851640727680820 : Rat) / 26344888058468211804891)
def q11EdgeS004G034082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F03LogP1 : Rat := ((751674151831324969 : Rat) / 266109980388567796009)
def q11EdgeS004G034082F03LogP2 : Rat := ((565014030531341782247453842082850961 : Rat) / 70814521662403937000183071735291836328081)
def q11EdgeS004G034082F03LogP3 : Rat := ((424706442172444684477714499314584383367666081584945209 : Rat) / 18844450970808121034831861772662699073122800252792793606428729)
def q11EdgeS004G034082F03LogP4 : Rat := ((319240854697272023672356794670331085619296306477869545232548605738623521 : Rat) / 5014696478275076453143258027829164245988411699023218873984920804223457801069142561)
def q11EdgeS004G034082F03LogP5 : Rat := ((239965098684479204044713865266891722158045215361386238485961469661306130512960091697995849 : Rat) / 1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049)
def q11EdgeS004G034082F03LogP6 : Rat := ((180375562022776100802422675796035652318945462725775710757921351632743068905804230872169680527672755532053681 : Rat) / 355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441)
theorem q11EdgeS004G034082F03LogH6_exact : hsum (q11EdgeS004G034082F03LogY ^ 2) 6 0 = q11EdgeS004G034082F03LogH6 := by
  have hBridge1 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt2 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge6 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge8 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G034082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G034082F03LogH5_exact : hsum (q11EdgeS004G034082F03LogY ^ 2) 5 1 = q11EdgeS004G034082F03LogH5 := by
  have hBridge1 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt2 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge6 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge8 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (751674151831324969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 266109980388567796009 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH6)) = q11EdgeS004G034082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 5 0 q11EdgeS004G034082F03LogH6 q11EdgeS004G034082F03LogH5 q11EdgeS004G034082F03LogH6_exact hBridge32
theorem q11EdgeS004G034082F03LogH4_exact : hsum (q11EdgeS004G034082F03LogY ^ 2) 4 2 = q11EdgeS004G034082F03LogH4 := by
  have hBridge1 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt2 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge6 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge8 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogH4 = N3.frac (2933974851640727680820) (26344888058468211804891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2927209784274245756099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (751674151831324969 : Int) * (1 : Int) * (2927209784274245756099 : Int) = (751674151831324969 : Int) * 266109980388567796009 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH5) = N3.frac (751674151831324969) (2927209784274245756099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2927209784274245756099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26344888058468211804891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2927209784274245756099 + (751674151831324969 : Int) * 9) * (26344888058468211804891 : Int) = (2933974851640727680820 : Int) * 9 * 2927209784274245756099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH5)) = N3.frac (2933974851640727680820) (26344888058468211804891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26344888058468211804891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26344888058468211804891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2933974851640727680820 : Int) * 26344888058468211804891 = (2933974851640727680820 : Int) * 26344888058468211804891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH5)) = q11EdgeS004G034082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 4 1 q11EdgeS004G034082F03LogH5 q11EdgeS004G034082F03LogH4 q11EdgeS004G034082F03LogH5_exact hBridge32
theorem q11EdgeS004G034082F03LogH3_exact : hsum (q11EdgeS004G034082F03LogY ^ 2) 3 3 = q11EdgeS004G034082F03LogH3 := by
  have hBridge1 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt2 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge6 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge8 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogH3 = N3.frac (7026075395984700133441751161949397695242079) (49074463512045928341126868712557242575360133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F03LogH4 = N3.frac (2933974851640727680820) (26344888058468211804891) := rfl
  have hInt19 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26344888058468211804891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7010637644577989763018124101793891796480019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (751674151831324969 : Int) * (2933974851640727680820 : Int) * (7010637644577989763018124101793891796480019 : Int) = (2205393058101481489089580022215128394580 : Int) * 266109980388567796009 * 26344888058468211804891 := rfl
  have hBridge23 : ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH4) = N3.frac (2205393058101481489089580022215128394580) (7010637644577989763018124101793891796480019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7010637644577989763018124101793891796480019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49074463512045928341126868712557242575360133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7010637644577989763018124101793891796480019 + (2205393058101481489089580022215128394580 : Int) * 7) * (49074463512045928341126868712557242575360133 : Int) = (7026075395984700133441751161949397695242079 : Int) * 7 * 7010637644577989763018124101793891796480019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH4)) = N3.frac (7026075395984700133441751161949397695242079) (49074463512045928341126868712557242575360133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49074463512045928341126868712557242575360133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49074463512045928341126868712557242575360133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7026075395984700133441751161949397695242079 : Int) * 49074463512045928341126868712557242575360133 = (7026075395984700133441751161949397695242079 : Int) * 49074463512045928341126868712557242575360133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH4)) = q11EdgeS004G034082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 3 2 q11EdgeS004G034082F03LogH4 q11EdgeS004G034082F03LogH3 q11EdgeS004G034082F03LogH4_exact hBridge32
theorem q11EdgeS004G034082F03LogH2_exact : hsum (q11EdgeS004G034082F03LogY ^ 2) 2 4 = q11EdgeS004G034082F03LogH2 := by
  have hBridge1 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt2 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge6 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge8 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogH2 = N3.frac (13085611119089926578101245501332847141001829292637234578115961952) (65296022613850139385692401042276252288370502875927029846275545985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F03LogH3 = N3.frac (7026075395984700133441751161949397695242079) (49074463512045928341126868712557242575360133) := rfl
  have hInt19 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49074463512045928341126868712557242575360133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13059204522770027877138480208455250457674100575185405969255109197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (751674151831324969 : Int) * (7026075395984700133441751161949397695242079 : Int) * (13059204522770027877138480208455250457674100575185405969255109197 : Int) = (5281319263979740192553058575519336665545743490365721772170551 : Int) * 266109980388567796009 * 49074463512045928341126868712557242575360133 := rfl
  have hBridge23 : ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH3) = N3.frac (5281319263979740192553058575519336665545743490365721772170551) (13059204522770027877138480208455250457674100575185405969255109197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13059204522770027877138480208455250457674100575185405969255109197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65296022613850139385692401042276252288370502875927029846275545985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13059204522770027877138480208455250457674100575185405969255109197 + (5281319263979740192553058575519336665545743490365721772170551 : Int) * 5) * (65296022613850139385692401042276252288370502875927029846275545985 : Int) = (13085611119089926578101245501332847141001829292637234578115961952 : Int) * 5 * 13059204522770027877138480208455250457674100575185405969255109197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH3)) = N3.frac (13085611119089926578101245501332847141001829292637234578115961952) (65296022613850139385692401042276252288370502875927029846275545985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65296022613850139385692401042276252288370502875927029846275545985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65296022613850139385692401042276252288370502875927029846275545985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13085611119089926578101245501332847141001829292637234578115961952 : Int) * 65296022613850139385692401042276252288370502875927029846275545985 = (13085611119089926578101245501332847141001829292637234578115961952 : Int) * 65296022613850139385692401042276252288370502875927029846275545985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH3)) = q11EdgeS004G034082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 2 3 q11EdgeS004G034082F03LogH3 q11EdgeS004G034082F03LogH2 q11EdgeS004G034082F03LogH3_exact hBridge32
theorem q11EdgeS004G034082F03LogH1_exact : hsum (q11EdgeS004G034082F03LogY ^ 2) 1 5 = q11EdgeS004G034082F03LogH1 := by
  have hBridge1 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt2 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge6 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge8 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogH1 = N3.frac (5801810548046849779091633099567693935354997758302982907670721628721809643135011237443) (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F03LogH2 = N3.frac (13085611119089926578101245501332847141001829292637234578115961952) (65296022613850139385692401042276252288370502875927029846275545985) := rfl
  have hInt19 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65296022613850139385692401042276252288370502875927029846275545985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (751674151831324969 : Int) * (13085611119089926578101245501332847141001829292637234578115961952 : Int) * (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 : Int) = (9836115639136475711170077425009231238382245931165108218138099843715882900151579488 : Int) * 266109980388567796009 * 65296022613850139385692401042276252288370502875927029846275545985 := rfl
  have hBridge23 : ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH2) = N3.frac (9836115639136475711170077425009231238382245931165108218138099843715882900151579488) (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 + (9836115639136475711170077425009231238382245931165108218138099843715882900151579488 : Int) * 3) * (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 : Int) = (5801810548046849779091633099567693935354997758302982907670721628721809643135011237443 : Int) * 3 * 17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH2)) = N3.frac (5801810548046849779091633099567693935354997758302982907670721628721809643135011237443) (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5801810548046849779091633099567693935354997758302982907670721628721809643135011237443 : Int) * 17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 = (5801810548046849779091633099567693935354997758302982907670721628721809643135011237443 : Int) * 17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH2)) = q11EdgeS004G034082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 1 4 q11EdgeS004G034082F03LogH2 q11EdgeS004G034082F03LogH1 q11EdgeS004G034082F03LogH2_exact hBridge32
theorem q11EdgeS004G034082F03LogH0_exact : hsum (q11EdgeS004G034082F03LogY ^ 2) 0 6 = q11EdgeS004G034082F03LogH0 := by
  have hBridge1 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt2 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge6 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge8 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G034082F03LogH0 = N3.frac (4628267678880097186738280707662146061928597799495021077797552782655010800472971297672263323924680815919052) (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G034082F03LogH1 = N3.frac (5801810548046849779091633099567693935354997758302982907670721628721809643135011237443) (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865) := rfl
  have hInt19 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (751674151831324969 : Int) * (5801810548046849779091633099567693935354997758302982907670721628721809643135011237443 : Int) * (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 : Int) = (4361071022789150489922161264472053540543303897789779393307197826153695998891910461483540715674953614267 : Int) * 266109980388567796009 * 17375923297223139910141389066428054112349846537115453398357750586634281280704578973865 := rfl
  have hBridge23 : ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH1) = N3.frac (4361071022789150489922161264472053540543303897789779393307197826153695998891910461483540715674953614267) (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 + (4361071022789150489922161264472053540543303897789779393307197826153695998891910461483540715674953614267 : Int) * 1) * (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 : Int) = (4628267678880097186738280707662146061928597799495021077797552782655010800472971297672263323924680815919052 : Int) * 1 * 4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH1)) = N3.frac (4628267678880097186738280707662146061928597799495021077797552782655010800472971297672263323924680815919052) (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4628267678880097186738280707662146061928597799495021077797552782655010800472971297672263323924680815919052 : Int) * 4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 = (4628267678880097186738280707662146061928597799495021077797552782655010800472971297672263323924680815919052 : Int) * 4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G034082F03LogY ^ 2) * q11EdgeS004G034082F03LogH1)) = q11EdgeS004G034082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 0 5 q11EdgeS004G034082F03LogH1 q11EdgeS004G034082F03LogH0 q11EdgeS004G034082F03LogH1_exact hBridge32
theorem q11EdgeS004G034082F03LogP0_exact : (q11EdgeS004G034082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F03LogP0 := by
  have hBridge1 : q11EdgeS004G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G034082F03LogP1_exact : (q11EdgeS004G034082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F03LogP1 := by
  have hBridge1 : q11EdgeS004G034082F03LogP1 = N3.frac (751674151831324969) (266109980388567796009) := rfl
  have hBridge2 : q11EdgeS004G034082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt4 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge8 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge10 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (751674151831324969 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 1 * 266109980388567796009 := rfl
  have hBridge15 : (q11EdgeS004G034082F03LogP0 * (q11EdgeS004G034082F03LogY ^ 2)) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (751674151831324969 : Int) * 266109980388567796009 = (751674151831324969 : Int) * 266109980388567796009 := rfl
  have hBridge19 : (q11EdgeS004G034082F03LogP0 * (q11EdgeS004G034082F03LogY ^ 2)) = q11EdgeS004G034082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 0 q11EdgeS004G034082F03LogP0 q11EdgeS004G034082F03LogP1 q11EdgeS004G034082F03LogP0_exact hBridge19
theorem q11EdgeS004G034082F03LogP2_exact : (q11EdgeS004G034082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F03LogP2 := by
  have hBridge1 : q11EdgeS004G034082F03LogP2 = N3.frac (565014030531341782247453842082850961) (70814521662403937000183071735291836328081) := rfl
  have hBridge2 : q11EdgeS004G034082F03LogP1 = N3.frac (751674151831324969) (266109980388567796009) := rfl
  have hBridge3 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt4 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge8 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge10 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge9.trans hBridge8
  have hInt11 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70814521662403937000183071735291836328081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751674151831324969 : Int) * (751674151831324969 : Int) * (70814521662403937000183071735291836328081 : Int) = (565014030531341782247453842082850961 : Int) * 266109980388567796009 * 266109980388567796009 := rfl
  have hBridge15 : (q11EdgeS004G034082F03LogP1 * (q11EdgeS004G034082F03LogY ^ 2)) = N3.frac (565014030531341782247453842082850961) (70814521662403937000183071735291836328081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70814521662403937000183071735291836328081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70814521662403937000183071735291836328081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (565014030531341782247453842082850961 : Int) * 70814521662403937000183071735291836328081 = (565014030531341782247453842082850961 : Int) * 70814521662403937000183071735291836328081 := rfl
  have hBridge19 : (q11EdgeS004G034082F03LogP1 * (q11EdgeS004G034082F03LogY ^ 2)) = q11EdgeS004G034082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 1 q11EdgeS004G034082F03LogP1 q11EdgeS004G034082F03LogP2 q11EdgeS004G034082F03LogP1_exact hBridge19
theorem q11EdgeS004G034082F03LogP3_exact : (q11EdgeS004G034082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F03LogP3 := by
  have hBridge1 : q11EdgeS004G034082F03LogP3 = N3.frac (424706442172444684477714499314584383367666081584945209) (18844450970808121034831861772662699073122800252792793606428729) := rfl
  have hBridge2 : q11EdgeS004G034082F03LogP2 = N3.frac (565014030531341782247453842082850961) (70814521662403937000183071735291836328081) := rfl
  have hBridge3 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt4 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge8 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge10 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge9.trans hBridge8
  have hInt11 : (70814521662403937000183071735291836328081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18844450970808121034831861772662699073122800252792793606428729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565014030531341782247453842082850961 : Int) * (751674151831324969 : Int) * (18844450970808121034831861772662699073122800252792793606428729 : Int) = (424706442172444684477714499314584383367666081584945209 : Int) * 70814521662403937000183071735291836328081 * 266109980388567796009 := rfl
  have hBridge15 : (q11EdgeS004G034082F03LogP2 * (q11EdgeS004G034082F03LogY ^ 2)) = N3.frac (424706442172444684477714499314584383367666081584945209) (18844450970808121034831861772662699073122800252792793606428729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18844450970808121034831861772662699073122800252792793606428729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18844450970808121034831861772662699073122800252792793606428729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (424706442172444684477714499314584383367666081584945209 : Int) * 18844450970808121034831861772662699073122800252792793606428729 = (424706442172444684477714499314584383367666081584945209 : Int) * 18844450970808121034831861772662699073122800252792793606428729 := rfl
  have hBridge19 : (q11EdgeS004G034082F03LogP2 * (q11EdgeS004G034082F03LogY ^ 2)) = q11EdgeS004G034082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 2 q11EdgeS004G034082F03LogP2 q11EdgeS004G034082F03LogP3 q11EdgeS004G034082F03LogP2_exact hBridge19
theorem q11EdgeS004G034082F03LogP4_exact : (q11EdgeS004G034082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F03LogP4 := by
  have hBridge1 : q11EdgeS004G034082F03LogP4 = N3.frac (319240854697272023672356794670331085619296306477869545232548605738623521) (5014696478275076453143258027829164245988411699023218873984920804223457801069142561) := rfl
  have hBridge2 : q11EdgeS004G034082F03LogP3 = N3.frac (424706442172444684477714499314584383367666081584945209) (18844450970808121034831861772662699073122800252792793606428729) := rfl
  have hBridge3 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt4 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge8 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge10 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge9.trans hBridge8
  have hInt11 : (18844450970808121034831861772662699073122800252792793606428729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5014696478275076453143258027829164245988411699023218873984920804223457801069142561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (424706442172444684477714499314584383367666081584945209 : Int) * (751674151831324969 : Int) * (5014696478275076453143258027829164245988411699023218873984920804223457801069142561 : Int) = (319240854697272023672356794670331085619296306477869545232548605738623521 : Int) * 18844450970808121034831861772662699073122800252792793606428729 * 266109980388567796009 := rfl
  have hBridge15 : (q11EdgeS004G034082F03LogP3 * (q11EdgeS004G034082F03LogY ^ 2)) = N3.frac (319240854697272023672356794670331085619296306477869545232548605738623521) (5014696478275076453143258027829164245988411699023218873984920804223457801069142561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5014696478275076453143258027829164245988411699023218873984920804223457801069142561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5014696478275076453143258027829164245988411699023218873984920804223457801069142561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (319240854697272023672356794670331085619296306477869545232548605738623521 : Int) * 5014696478275076453143258027829164245988411699023218873984920804223457801069142561 = (319240854697272023672356794670331085619296306477869545232548605738623521 : Int) * 5014696478275076453143258027829164245988411699023218873984920804223457801069142561 := rfl
  have hBridge19 : (q11EdgeS004G034082F03LogP3 * (q11EdgeS004G034082F03LogY ^ 2)) = q11EdgeS004G034082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 3 q11EdgeS004G034082F03LogP3 q11EdgeS004G034082F03LogP4 q11EdgeS004G034082F03LogP3_exact hBridge19
theorem q11EdgeS004G034082F03LogP5_exact : (q11EdgeS004G034082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F03LogP5 := by
  have hBridge1 : q11EdgeS004G034082F03LogP5 = N3.frac (239965098684479204044713865266891722158045215361386238485961469661306130512960091697995849) (1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049) := rfl
  have hBridge2 : q11EdgeS004G034082F03LogP4 = N3.frac (319240854697272023672356794670331085619296306477869545232548605738623521) (5014696478275076453143258027829164245988411699023218873984920804223457801069142561) := rfl
  have hBridge3 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt4 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge8 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge10 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge9.trans hBridge8
  have hInt11 : (5014696478275076453143258027829164245988411699023218873984920804223457801069142561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319240854697272023672356794670331085619296306477869545232548605738623521 : Int) * (751674151831324969 : Int) * (1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049 : Int) = (239965098684479204044713865266891722158045215361386238485961469661306130512960091697995849 : Int) * 5014696478275076453143258027829164245988411699023218873984920804223457801069142561 * 266109980388567796009 := rfl
  have hBridge15 : (q11EdgeS004G034082F03LogP4 * (q11EdgeS004G034082F03LogY ^ 2)) = N3.frac (239965098684479204044713865266891722158045215361386238485961469661306130512960091697995849) (1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239965098684479204044713865266891722158045215361386238485961469661306130512960091697995849 : Int) * 1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049 = (239965098684479204044713865266891722158045215361386238485961469661306130512960091697995849 : Int) * 1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049 := rfl
  have hBridge19 : (q11EdgeS004G034082F03LogP4 * (q11EdgeS004G034082F03LogY ^ 2)) = q11EdgeS004G034082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 4 q11EdgeS004G034082F03LogP4 q11EdgeS004G034082F03LogP5 q11EdgeS004G034082F03LogP4_exact hBridge19
theorem q11EdgeS004G034082F03LogP6_exact : (q11EdgeS004G034082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F03LogP6 := by
  have hBridge1 : q11EdgeS004G034082F03LogP6 = N3.frac (180375562022776100802422675796035652318945462725775710757921351632743068905804230872169680527672755532053681) (355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441) := rfl
  have hBridge2 : q11EdgeS004G034082F03LogP5 = N3.frac (239965098684479204044713865266891722158045215361386238485961469661306130512960091697995849) (1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049) := rfl
  have hBridge3 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hInt4 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge8 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge10 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge9.trans hBridge8
  have hInt11 : (1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239965098684479204044713865266891722158045215361386238485961469661306130512960091697995849 : Int) * (751674151831324969 : Int) * (355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441 : Int) = (180375562022776100802422675796035652318945462725775710757921351632743068905804230872169680527672755532053681 : Int) * 1334460781488400587661863938354307073127865655295016247735713011494619654970874282023313068747187839049 * 266109980388567796009 := rfl
  have hBridge15 : (q11EdgeS004G034082F03LogP5 * (q11EdgeS004G034082F03LogY ^ 2)) = N3.frac (180375562022776100802422675796035652318945462725775710757921351632743068905804230872169680527672755532053681) (355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (180375562022776100802422675796035652318945462725775710757921351632743068905804230872169680527672755532053681 : Int) * 355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441 = (180375562022776100802422675796035652318945462725775710757921351632743068905804230872169680527672755532053681 : Int) * 355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441 := rfl
  have hBridge19 : (q11EdgeS004G034082F03LogP5 * (q11EdgeS004G034082F03LogY ^ 2)) = q11EdgeS004G034082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03LogY ^ 2) 5 q11EdgeS004G034082F03LogP5 q11EdgeS004G034082F03LogP6 q11EdgeS004G034082F03LogP5_exact hBridge19
def q11EdgeS004G034082F03LogPositive : QI := ⟨((1846816866441 : Rat) / 549755813888), ((923408433221 : Rat) / 274877906944)⟩
theorem q11EdgeS004G034082F03LogPositive_exact : logPos q11EdgeS004G034082F03LogArgument q11EdgeS004G034082F03LogK = q11EdgeS004G034082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G034082F03LogArgument q11EdgeS004G034082F03LogK q11EdgeS004G034082F03LogDown q11EdgeS004G034082F03LogUp q11EdgeS004G034082F03LogY q11EdgeS004G034082F03LogH0 q11EdgeS004G034082F03LogP6 q11EdgeS004G034082F03LogPositive
    q11EdgeS004G034082F03LogDown_exact q11EdgeS004G034082F03LogUp_exact q11EdgeS004G034082F03LogY_exact q11EdgeS004G034082F03LogH0_exact q11EdgeS004G034082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F03LogDown = N3.frac (7722943155) (8589934592) := rfl
  have hBridge5 : q11EdgeS004G034082F03LogUp = N3.frac (988536723841) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082F03LogY = N3.frac (-866991437) (16312877747) := rfl
  have hBridge7 : q11EdgeS004G034082F03LogH0 = N3.frac (4628267678880097186738280707662146061928597799495021077797552782655010800472971297672263323924680815919052) (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785) := rfl
  have hBridge8 : q11EdgeS004G034082F03LogP6 = N3.frac (180375562022776100802422675796035652318945462725775710757921351632743068905804230872169680527672755532053681) (355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (8589934592 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8589934591 rfl
  have hInt11 : (0 : Int) * 8589934592 < (7722943155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7722943154 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G034082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (16312877747 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16312877746 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-866991437 : Int) * 1 < (0 : Int) * 16312877747 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 866991436 rfl
  have hBridge16 : q11EdgeS004G034082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G034082F03LogY) = N3.frac (866991437) (16312877747) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-866991437) (16312877747))
  have hInt18 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-866991437 : Int) * (4628267678880097186738280707662146061928597799495021077797552782655010800472971297672263323924680815919052 : Int) * (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 : Int) = (-4012668445732910010629879333645380924735365997579226198584989082117416489152581665028630334251855500359991369157724 : Int) * 16312877747 * 4623906607857308036248358546397674008388054495597231298404245584828857104474079387210779783209005862304785 := rfl
  have hBridge22 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0) = N3.frac (-4012668445732910010629879333645380924735365997579226198584989082117416489152581665028630334251855500359991369157724) (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4012668445732910010629879333645380924735365997579226198584989082117416489152581665028630334251855500359991369157724 : Int) * (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 : Int) = (-8025336891465820021259758667290761849470731995158452397169978164234832978305163330057260668503711000719982738315448 : Int) * 1 * 75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) = N3.frac (-8025336891465820021259758667290761849470731995158452397169978164234832978305163330057260668503711000719982738315448) (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5792920377627276170480270069114744203512483898763696209702940958485756773180958248861165245135868124276711108793894572444078060671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (866991437 : Int) * (180375562022776100802422675796035652318945462725775710757921351632743068905804230872169680527672755532053681 : Int) * (5792920377627276170480270069114744203512483898763696209702940958485756773180958248861165245135868124276711108793894572444078060671427 : Int) = (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597 : Int) * 16312877747 * 355113332391191135338082422344456757211084608930938015304856618839084148086514698065502841111671829184873686455997356555441 := rfl
  have hBridge32 : ((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) = N3.frac (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597) (5792920377627276170480270069114744203512483898763696209702940958485756773180958248861165245135868124276711108793894572444078060671427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (16312877747 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-866991437 : Int) * (-866991437 : Int) * (266109980388567796009 : Int) = (751674151831324969 : Int) * 16312877747 * 16312877747 := rfl
  have hBridge37 : (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) = N3.frac (751674151831324969) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G034082F03LogY ^ 2) = (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogY) := pow_two q11EdgeS004G034082F03LogY
  have hBridge39 : (q11EdgeS004G034082F03LogY ^ 2) = N3.frac (751674151831324969) (266109980388567796009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 266109980388567796009 - (751674151831324969 : Int) * 1) * (266109980388567796009 : Int) = (265358306236736471040 : Int) * 1 * 266109980388567796009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2)) = N3.frac (265358306236736471040) (266109980388567796009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5792920377627276170480270069114744203512483898763696209702940958485756773180958248861165245135868124276711108793894572444078060671427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (266109980388567796009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5776557261500924195277450395262271536121518894174572117049750778609836279847763427633904721170387300413725196891667624153750563717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (265358306236736471040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597 : Int) * 266109980388567796009 * (5776557261500924195277450395262271536121518894174572117049750778609836279847763427633904721170387300413725196891667624153750563717120 : Int) = (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597 : Int) * 5792920377627276170480270069114744203512483898763696209702940958485756773180958248861165245135868124276711108793894572444078060671427 * (265358306236736471040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))) = N3.frac (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597) (5776557261500924195277450395262271536121518894174572117049750778609836279847763427633904721170387300413725196891667624153750563717120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5776557261500924195277450395262271536121518894174572117049750778609836279847763427633904721170387300413725196891667624153750563717120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597 : Int) * (2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560 : Int) = (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597 : Int) * 1 * 5776557261500924195277450395262271536121518894174572117049750778609836279847763427633904721170387300413725196891667624153750563717120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2)))) = N3.frac (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597) (2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G034082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G034082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G034082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G034082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((988536723841 : Int) * 8589934592 - (7722943155 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 8589934592 := rfl
  have hBridge71 : (q11EdgeS004G034082F03LogUp - q11EdgeS004G034082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (988536723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7722943155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 8589934592 * (988536723840 : Int) = (1 : Int) * 1099511627776 * (7722943155 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G034082F03LogUp - q11EdgeS004G034082F03LogDown) / q11EdgeS004G034082F03LogDown) = N3.frac (1) (988536723840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8025336891465820021259758667290761849470731995158452397169978164234832978305163330057260668503711000719982738315448 : Int) * 2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560 - (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597 : Int) * 75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395) * (222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120 : Int) = (-23662108938872965289741161721691180867222445014413231412577941387513573535749842931897367651393459621474564387469931534112240906119257 : Int) * 75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 * 2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) = N3.frac (-23662108938872965289741161721691180867222445014413231412577941387513573535749842931897367651393459621474564387469931534112240906119257) (222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G034082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23662108938872965289741161721691180867222445014413231412577941387513573535749842931897367651393459621474564387469931534112240906119257 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120) * (4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 : Int) = (14249968224486781418566849362698519961477201650486299571568423405834111477566645315077809390459014296816508887710129362091171182310048824717903698379 : Int) * 222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) + ((q11EdgeS004G034082F03LogK : Rat) * L2.lo)) = N3.frac (14249968224486781418566849362698519961477201650486299571568423405834111477566645315077809390459014296816508887710129362091171182310048824717903698379) (4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (74132484855928527172727280072532484713559492475240342168805134992159565591379630654635110588353303688642806693443067843306465567703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8025336891465820021259758667290761849470731995158452397169978164234832978305163330057260668503711000719982738315448 : Int) * 2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560 + (156384067717809278363949288769790069107234909053250220409706591785054209562433227764542154628517920584484920451329597 : Int) * 75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395) * (74132484855928527172727280072532484713559492475240342168805134992159565591379630654635110588353303688642806693443067843306465567703040 : Int) = (-7887369646290980402198244393020770939677324822247529632800649062326543480311569344516365012225461293994250531903387174478163800453773 : Int) * 75429223207521735615840117496807883343993785521851383922550534411077663863018063773942125924027675981184273358119395 * 2888278630750462097638725197631135768060759447087286058524875389304918139923881713816952360585193650206862598445833812076875281858560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) = N3.frac (-7887369646290980402198244393020770939677324822247529632800649062326543480311569344516365012225461293994250531903387174478163800453773) (74132484855928527172727280072532484713559492475240342168805134992159565591379630654635110588353303688642806693443067843306465567703040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (74132484855928527172727280072532484713559492475240342168805134992159565591379630654635110588353303688642806693443067843306465567703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (988536723840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7887369646290980402198244393020770939677324822247529632800649062326543480311569344516365012225461293994250531903387174478163800453773 : Int) * 988536723840 + (1 : Int) * 74132484855928527172727280072532484713559492475240342168805134992159565591379630654635110588353303688642806693443067843306465567703040) * (222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120 : Int) = (-23662108938647964785178767848729540788328094436633258046427231918007620203293804431877050864616436820982465033947612103002097722480551 : Int) * 74132484855928527172727280072532484713559492475240342168805134992159565591379630654635110588353303688642806693443067843306465567703040 * 988536723840 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) + ((q11EdgeS004G034082F03LogUp - q11EdgeS004G034082F03LogDown) / q11EdgeS004G034082F03LogDown)) = N3.frac (-23662108938647964785178767848729540788328094436633258046427231918007620203293804431877050864616436820982465033947612103002097722480551) (222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G034082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23662108938647964785178767848729540788328094436633258046427231918007620203293804431877050864616436820982465033947612103002097722480551 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120) * (4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 : Int) = (14249968224491072962635650882966017367225287812650376579565060785606956907272992123032649292776971550469303268133629785263927096693753048687355545141 : Int) * 222397454567785581518181840217597454140678477425721026506415404976478696774138891963905331765059911065928420080329203529919396703109120 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) + ((q11EdgeS004G034082F03LogUp - q11EdgeS004G034082F03LogDown) / q11EdgeS004G034082F03LogDown)) + ((q11EdgeS004G034082F03LogK : Rat) * L2.hi)) = N3.frac (14249968224491072962635650882966017367225287812650376579565060785606956907272992123032649292776971550469303268133629785263927096693753048687355545141) (4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3693633732882 : Int) * 4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 ≤ (14249968224486781418566849362698519961477201650486299571568423405834111477566645315077809390459014296816508887710129362091171182310048824717903698379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1680945384651148683863380905495056272106788332063850703281532922350064646504569919632019168210334287276324165007576220082376070817999415104822575104 rfl
  have hInt115 : (14249968224486781418566849362698519961477201650486299571568423405834111477566645315077809390459014296816508887710129362091171182310048824717903698379 : Int) * 1099511627776 < ((3693633732882 : Int)+1) * 4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2560949424457310436280163105002942044480249277527080741008922037070686863622285777311365608192328201011189950904464557694712031582000584895177424895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) + ((q11EdgeS004G034082F03LogK : Rat) * L2.lo))) = N3.frac (3693633732882) 1099511627776 := root129_rdn_cert (3693633732882 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3693633732884 : Int)-1) * 4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 < (14249968224491072962635650882966017367225287812650376579565060785606956907272992123032649292776971550469303268133629785263927096693753048687355545141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157653180303087250499364434932413113244764577471453427439853502596877629185400717782649870778142949457148575597221322263211113596875546840757436415 rfl
  have hInt119 : (14249968224491072962635650882966017367225287812650376579565060785606956907272992123032649292776971550469303268133629785263927096693753048687355545141 : Int) * 1099511627776 ≤ (3693633732884 : Int) * 4241894809108459120143544010497998316587037609590931444290454959420751510126855696943384776402662488287514115912040777777088102400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2084241628805371869644179575565585203342273032119478016850601456823873880941454979160734905624519538830365540314819455513876988803124453159242563584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) + ((q11EdgeS004G034082F03LogUp - q11EdgeS004G034082F03LogDown) / q11EdgeS004G034082F03LogDown)) + ((q11EdgeS004G034082F03LogK : Rat) * L2.hi))) = N3.frac (3693633732884) 1099511627776 := root129_rup_cert (3693633732884 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G034082F03LogPositive.lo = N3.frac (1846816866441) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G034082F03LogPositive.hi = N3.frac (923408433221) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3693633732882 : Int) * 549755813888 = (1846816866441 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) + ((q11EdgeS004G034082F03LogK : Rat) * L2.lo))) = q11EdgeS004G034082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3693633732884 : Int) * 274877906944 = (923408433221 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G034082F03LogY * q11EdgeS004G034082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G034082F03LogY) * q11EdgeS004G034082F03LogP6) / ((1 : Rat) - (q11EdgeS004G034082F03LogY ^ 2))))) + ((q11EdgeS004G034082F03LogUp - q11EdgeS004G034082F03LogDown) / q11EdgeS004G034082F03LogDown)) + ((q11EdgeS004G034082F03LogK : Rat) * L2.hi))) = q11EdgeS004G034082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G034082F03LogValue : QI := ⟨((1846816866441 : Rat) / 549755813888), ((923408433221 : Rat) / 274877906944)⟩
theorem q11EdgeS004G034082F03LogValue_exact : logI q11EdgeS004G034082F03LogArgument = q11EdgeS004G034082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G034082F03LogArgument q11EdgeS004G034082F03LogK q11EdgeS004G034082F03LogPositive q11EdgeS004G034082F03LogValue q11EdgeS004G034082F03LogK_exact q11EdgeS004G034082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F03LogArgument = N3.frac (2036263154977049656803854111706661719148521) (70776803295284292617219560813488025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70776803295284292617219560813488025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70776803295284292617219560813488024999999 rfl
  have hInt7 : (0 : Int) * 70776803295284292617219560813488025000000 < (2036263154977049656803854111706661719148521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2036263154977049656803854111706661719148520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G034082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F03LogPositive.lo = N3.frac (1846816866441) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G034082F03LogPositive.hi = N3.frac (923408433221) (274877906944) := rfl
  have hBridge11 : q11EdgeS004G034082F03LogValue.lo = N3.frac (1846816866441) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G034082F03LogValue.hi = N3.frac (923408433221) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1846816866441 : Int) * 549755813888 = (1846816866441 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G034082F03LogPositive.lo = q11EdgeS004G034082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (923408433221 : Int) * 274877906944 = (923408433221 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS004G034082F03LogPositive.hi = q11EdgeS004G034082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G034082F03AtanMagnitude : Rat := ((467499260248782389263 : Rat) / 87726297830000000000)
def q11EdgeS004G034082F03AtanReduced : Rat := ((87726297830000000000 : Rat) / 467499260248782389263)
def q11EdgeS004G034082F03AtanRatio : Rat := ((-116594068928782389263 : Rat) / 1957723338825129557052)
def q11EdgeS004G034082F03AtanDown : Rat := ((-16370614271 : Rat) / 274877906944)
def q11EdgeS004G034082F03AtanUp : Rat := ((-65482457083 : Rat) / 1099511627776)
def q11EdgeS004G034082F03AtanIndex : Nat := 1
theorem q11EdgeS004G034082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G034082F03AtanArgument = q11EdgeS004G034082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G034082F03AtanArgument = N3.frac (467499260248782389263) (87726297830000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt5 : (0 : Int) * 87726297830000000000 ≤ (467499260248782389263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 467499260248782389263 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G034082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G034082F03AtanMagnitude = N3.frac (467499260248782389263) (87726297830000000000) := rfl
  have hInt8 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (467499260248782389263 : Int) * 87726297830000000000 = (467499260248782389263 : Int) * 87726297830000000000 := rfl
  have hBridge11 : q11EdgeS004G034082F03AtanArgument = q11EdgeS004G034082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G034082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G034082F03AtanMagnitude = q11EdgeS004G034082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G034082F03AtanMagnitude = N3.frac (467499260248782389263) (87726297830000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt5 : (1 : Int) * 87726297830000000000 < (467499260248782389263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379772962418782389262 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (87726297830000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 87726297830000000000 * (467499260248782389263 : Int) = (87726297830000000000 : Int) * 1 * (467499260248782389263 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G034082F03AtanMagnitude) = N3.frac (87726297830000000000) (467499260248782389263) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G034082F03AtanReduced = N3.frac (87726297830000000000) (467499260248782389263) := rfl
  have hInt14 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (87726297830000000000 : Int) * 467499260248782389263 = (87726297830000000000 : Int) * 467499260248782389263 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G034082F03AtanMagnitude) = q11EdgeS004G034082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G034082F03AtanIndex_exact : atIdx q11EdgeS004G034082F03AtanReduced = q11EdgeS004G034082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G034082F03AtanReduced = N3.frac (87726297830000000000) (467499260248782389263) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (467499260248782389263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467499260248782389262 rfl
  have hInt12 : (1 : Int) * 467499260248782389263 ≤ (87726297830000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 234311122391217610737 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G034082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (467499260248782389263 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467499260248782389262 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (87726297830000000000 : Int) * 8 < (3 : Int) * 467499260248782389263 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700687398106347167788 rfl
  have hBridge25 : q11EdgeS004G034082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G034082F03AtanIndex]
theorem q11EdgeS004G034082F03AtanRatio_exact : (q11EdgeS004G034082F03AtanReduced - (q11EdgeS004G034082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G034082F03AtanReduced * ((q11EdgeS004G034082F03AtanIndex : Rat) / 4)) = q11EdgeS004G034082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G034082F03AtanReduced = N3.frac (87726297830000000000) (467499260248782389263) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G034082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G034082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G034082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G034082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1869997040995129557052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((87726297830000000000 : Int) * 4 - (1 : Int) * 467499260248782389263) * (1869997040995129557052 : Int) = (-116594068928782389263 : Int) * 467499260248782389263 * 4 := rfl
  have hBridge16 : (q11EdgeS004G034082F03AtanReduced - ((q11EdgeS004G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-116594068928782389263) (1869997040995129557052) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (87726297830000000000 : Int) * (1 : Int) * (467499260248782389263 : Int) = (21931574457500000000 : Int) * 467499260248782389263 * 4 := rfl
  have hBridge22 : (q11EdgeS004G034082F03AtanReduced * ((q11EdgeS004G034082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (21931574457500000000) (467499260248782389263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 467499260248782389263 + (21931574457500000000 : Int) * 1) * (467499260248782389263 : Int) = (489430834706282389263 : Int) * 1 * 467499260248782389263 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G034082F03AtanReduced * ((q11EdgeS004G034082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (489430834706282389263) (467499260248782389263) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1869997040995129557052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (467499260248782389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1957723338825129557052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (489430834706282389263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-116594068928782389263 : Int) * 467499260248782389263 * (1957723338825129557052 : Int) = (-116594068928782389263 : Int) * 1869997040995129557052 * (489430834706282389263 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G034082F03AtanReduced - ((q11EdgeS004G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F03AtanReduced * ((q11EdgeS004G034082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-116594068928782389263) (1957723338825129557052) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G034082F03AtanRatio = N3.frac (-116594068928782389263) (1957723338825129557052) := rfl
  have hInt35 : (1957723338825129557052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1957723338825129557052 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-116594068928782389263 : Int) * 1957723338825129557052 = (-116594068928782389263 : Int) * 1957723338825129557052 := rfl
  have hBridge38 : ((q11EdgeS004G034082F03AtanReduced - ((q11EdgeS004G034082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G034082F03AtanReduced * ((q11EdgeS004G034082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G034082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G034082F03AtanDown_exact : rdn q11EdgeS004G034082F03AtanRatio = q11EdgeS004G034082F03AtanDown := by
  have hBridge1 : q11EdgeS004G034082F03AtanRatio = N3.frac (-116594068928782389263) (1957723338825129557052) := rfl
  have hInt2 : 0 < (1957723338825129557052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-65482457084 : Int) * 1957723338825129557052 ≤ (-116594068928782389263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49067764153924587280 rfl
  have hInt4 : (-116594068928782389263 : Int) * 1099511627776 < ((-65482457084 : Int)+1) * 1957723338825129557052 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1908655574671204969771 rfl
  have hBridge5 : (rdn q11EdgeS004G034082F03AtanRatio) = N3.frac (-65482457084) 1099511627776 := root129_rdn_cert (-65482457084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-65482457084 : Int) * 274877906944 = (-16370614271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G034082F03AtanRatio) = q11EdgeS004G034082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G034082F03AtanUp_exact : rup q11EdgeS004G034082F03AtanRatio = q11EdgeS004G034082F03AtanUp := by
  have hBridge1 : q11EdgeS004G034082F03AtanRatio = N3.frac (-116594068928782389263) (1957723338825129557052) := rfl
  have hInt2 : 0 < (1957723338825129557052 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-65482457083 : Int)-1) * 1957723338825129557052 < (-116594068928782389263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49067764153924587279 rfl
  have hInt4 : (-116594068928782389263 : Int) * 1099511627776 ≤ (-65482457083 : Int) * 1957723338825129557052 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1908655574671204969772 rfl
  have hBridge5 : (rup q11EdgeS004G034082F03AtanRatio) = N3.frac (-65482457083) 1099511627776 := root129_rup_cert (-65482457083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G034082F03AtanUp = N3.frac (-65482457083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-65482457083 : Int) * 1099511627776 = (-65482457083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G034082F03AtanRatio) = q11EdgeS004G034082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G034082F03AtanH0 : Rat := ((774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703 : Rat) / (315 * 2 ^ 380))
def q11EdgeS004G034082F03AtanH1 : Rat := ((3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657 : Rat) / (315 * 2 ^ 304))
def q11EdgeS004G034082F03AtanH2 : Rat := ((27106965964468953753117764277332592529139359014876330127962434317102703 : Rat) / (315 * 2 ^ 228))
def q11EdgeS004G034082F03AtanH3 : Rat := ((51239583312101960891102996038558594210130386205 : Rat) / (63 * 2 ^ 152))
def q11EdgeS004G034082F03AtanH4 : Rat := ((75338593443688067077957 : Rat) / (9 * 2 ^ 76))
def q11EdgeS004G034082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G034082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G034082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G034082F03AtanP1 : Rat := ((267997011609868861441 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G034082F03AtanP2 : Rat := ((71822398231820185308262333857341656596481 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G034082F03AtanP3 : Rat := ((19248188092781738987682687068643249533367722945727674637189121 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G034082F03AtanP4 : Rat := ((5158456887770167281028138377778822985810646918856559754036861435944352980861583361 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G034082F03AtanP5 : Rat := ((1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G034082F03AtanP6 : Rat := ((370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G034082F03AtanH6_exact : hsum (-q11EdgeS004G034082F03AtanDown ^ 2) 6 0 = q11EdgeS004G034082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge8 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (-267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G034082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G034082F03AtanH5_exact : hsum (-q11EdgeS004G034082F03AtanDown ^ 2) 5 1 = q11EdgeS004G034082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge8 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (-267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-267997011609868861441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH6)) = q11EdgeS004G034082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F03AtanDown ^ 2) 5 0 q11EdgeS004G034082F03AtanH6 q11EdgeS004G034082F03AtanH5 q11EdgeS004G034082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_69b8d479e47b19ea : q11EdgeS004G034082F03AtanH4 = N3.frac (75338593443688067077957) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanH4_exact : hsum (-q11EdgeS004G034082F03AtanDown ^ 2) 4 2 = q11EdgeS004G034082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge8 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (-267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F03AtanH4 = N3.frac (75338593443688067077957) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69b8d479e47b19ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-267997011609868861441 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-24363364691806260131 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH5) = N3.frac (-24363364691806260131) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-24363364691806260131 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75338593443688067077957 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH5)) = N3.frac (75338593443688067077957) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75338593443688067077957 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75338593443688067077957 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH5)) = q11EdgeS004G034082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F03AtanDown ^ 2) 4 1 q11EdgeS004G034082F03AtanH5 q11EdgeS004G034082F03AtanH4 q11EdgeS004G034082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d380ffc54cb249bd : q11EdgeS004G034082F03AtanH3 = N3.frac (51239583312101960891102996038558594210130386205) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanH3_exact : hsum (-q11EdgeS004G034082F03AtanDown ^ 2) 3 3 = q11EdgeS004G034082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge8 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (-267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F03AtanH3 = N3.frac (51239583312101960891102996038558594210130386205) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d380ffc54cb249bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F03AtanH4 = N3.frac (75338593443688067077957) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_69b8d479e47b19ea
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-267997011609868861441 : Int) * (75338593443688067077957 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-20190517901799260999328408803318671378356037 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH4) = N3.frac (-20190517901799260999328408803318671378356037) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-20190517901799260999328408803318671378356037 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51239583312101960891102996038558594210130386205 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH4)) = N3.frac (51239583312101960891102996038558594210130386205) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51239583312101960891102996038558594210130386205 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51239583312101960891102996038558594210130386205 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH4)) = q11EdgeS004G034082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F03AtanDown ^ 2) 3 2 q11EdgeS004G034082F03AtanH4 q11EdgeS004G034082F03AtanH3 q11EdgeS004G034082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7e85358b827752f2 : q11EdgeS004G034082F03AtanH2 = N3.frac (27106965964468953753117764277332592529139359014876330127962434317102703) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanH2_exact : hsum (-q11EdgeS004G034082F03AtanDown ^ 2) 2 4 = q11EdgeS004G034082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge8 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (-267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F03AtanH2 = N3.frac (27106965964468953753117764277332592529139359014876330127962434317102703) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7e85358b827752f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F03AtanH3 = N3.frac (51239583312101960891102996038558594210130386205) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_d380ffc54cb249bd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-267997011609868861441 : Int) * (51239583312101960891102996038558594210130386205 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-13732055203778231981317386076639037977376512608913386598000962821405 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH3) = N3.frac (-13732055203778231981317386076639037977376512608913386598000962821405) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-13732055203778231981317386076639037977376512608913386598000962821405 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27106965964468953753117764277332592529139359014876330127962434317102703 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH3)) = N3.frac (27106965964468953753117764277332592529139359014876330127962434317102703) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27106965964468953753117764277332592529139359014876330127962434317102703 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27106965964468953753117764277332592529139359014876330127962434317102703 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH3)) = q11EdgeS004G034082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F03AtanDown ^ 2) 2 3 q11EdgeS004G034082F03AtanH3 q11EdgeS004G034082F03AtanH2 q11EdgeS004G034082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f20971db8d2404c : q11EdgeS004G034082F03AtanH1 = N3.frac (3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanH1_exact : hsum (-q11EdgeS004G034082F03AtanDown ^ 2) 1 5 = q11EdgeS004G034082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge8 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (-267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F03AtanH1 = N3.frac (3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2f20971db8d2404c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F03AtanH2 = N3.frac (27106965964468953753117764277332592529139359014876330127962434317102703) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7e85358b827752f2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-267997011609868861441 : Int) * (27106965964468953753117764277332592529139359014876330127962434317102703 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-7264585872288106278003412042934124554498528988669764506966346753828246238210904832473575023 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH2) = N3.frac (-7264585872288106278003412042934124554498528988669764506966346753828246238210904832473575023) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-7264585872288106278003412042934124554498528988669764506966346753828246238210904832473575023 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH2)) = N3.frac (3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH2)) = q11EdgeS004G034082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F03AtanDown ^ 2) 1 4 q11EdgeS004G034082F03AtanH2 q11EdgeS004G034082F03AtanH1 q11EdgeS004G034082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aa6356e0b04d35c7 : q11EdgeS004G034082F03AtanH0 = N3.frac (774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanH0_exact : hsum (-q11EdgeS004G034082F03AtanDown ^ 2) 0 6 = q11EdgeS004G034082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge8 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (-267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G034082F03AtanH0 = N3.frac (774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aa6356e0b04d35c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G034082F03AtanH1 = N3.frac (3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2f20971db8d2404c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-267997011609868861441 : Int) * (3414955854369648518652985344484821186011968372370103136561749608161532337364194761555634016657 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-915197963750692330895272765366985835737299599441317053016930434480369044513849422320972588863711207944494219022737 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH1) = N3.frac (-915197963750692330895272765366985835737299599441317053016930434480369044513849422320972588863711207944494219022737) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-915197963750692330895272765366985835737299599441317053016930434480369044513849422320972588863711207944494219022737 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH1)) = N3.frac (774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G034082F03AtanDown ^ 2)) * q11EdgeS004G034082F03AtanH1)) = q11EdgeS004G034082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G034082F03AtanDown ^ 2) 0 5 q11EdgeS004G034082F03AtanH1 q11EdgeS004G034082F03AtanH0 q11EdgeS004G034082F03AtanH1_exact hBridge33
theorem q11EdgeS004G034082F03AtanP0_exact : (q11EdgeS004G034082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G034082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G034082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_415ce9fdbc6f213e : q11EdgeS004G034082F03AtanP1 = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanP1_exact : (q11EdgeS004G034082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G034082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G034082F03AtanP1 = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_415ce9fdbc6f213e
  have hBridge2 : q11EdgeS004G034082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge10 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (267997011609868861441 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F03AtanP0 * (q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (267997011609868861441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (267997011609868861441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F03AtanP0 * (q11EdgeS004G034082F03AtanDown ^ 2)) = q11EdgeS004G034082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03AtanDown ^ 2) 0 q11EdgeS004G034082F03AtanP0 q11EdgeS004G034082F03AtanP1 q11EdgeS004G034082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b4d8e644d05cd37b : q11EdgeS004G034082F03AtanP2 = N3.frac (71822398231820185308262333857341656596481) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanP2_exact : (q11EdgeS004G034082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G034082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G034082F03AtanP2 = N3.frac (71822398231820185308262333857341656596481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4d8e644d05cd37b
  have hBridge2 : q11EdgeS004G034082F03AtanP1 = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_415ce9fdbc6f213e
  have hBridge3 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge10 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (267997011609868861441 : Int) * (267997011609868861441 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (71822398231820185308262333857341656596481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F03AtanP1 * (q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (71822398231820185308262333857341656596481) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71822398231820185308262333857341656596481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (71822398231820185308262333857341656596481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F03AtanP1 * (q11EdgeS004G034082F03AtanDown ^ 2)) = q11EdgeS004G034082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03AtanDown ^ 2) 1 q11EdgeS004G034082F03AtanP1 q11EdgeS004G034082F03AtanP2 q11EdgeS004G034082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b23a577efabb1e92 : q11EdgeS004G034082F03AtanP3 = N3.frac (19248188092781738987682687068643249533367722945727674637189121) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanP3_exact : (q11EdgeS004G034082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G034082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G034082F03AtanP3 = N3.frac (19248188092781738987682687068643249533367722945727674637189121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b23a577efabb1e92
  have hBridge2 : q11EdgeS004G034082F03AtanP2 = N3.frac (71822398231820185308262333857341656596481) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b4d8e644d05cd37b
  have hBridge3 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge10 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71822398231820185308262333857341656596481 : Int) * (267997011609868861441 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (19248188092781738987682687068643249533367722945727674637189121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F03AtanP2 * (q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (19248188092781738987682687068643249533367722945727674637189121) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19248188092781738987682687068643249533367722945727674637189121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (19248188092781738987682687068643249533367722945727674637189121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F03AtanP2 * (q11EdgeS004G034082F03AtanDown ^ 2)) = q11EdgeS004G034082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03AtanDown ^ 2) 2 q11EdgeS004G034082F03AtanP2 q11EdgeS004G034082F03AtanP3 q11EdgeS004G034082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d0ef9b7ac6a492bf : q11EdgeS004G034082F03AtanP4 = N3.frac (5158456887770167281028138377778822985810646918856559754036861435944352980861583361) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanP4_exact : (q11EdgeS004G034082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G034082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G034082F03AtanP4 = N3.frac (5158456887770167281028138377778822985810646918856559754036861435944352980861583361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0ef9b7ac6a492bf
  have hBridge2 : q11EdgeS004G034082F03AtanP3 = N3.frac (19248188092781738987682687068643249533367722945727674637189121) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b23a577efabb1e92
  have hBridge3 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge10 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19248188092781738987682687068643249533367722945727674637189121 : Int) * (267997011609868861441 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5158456887770167281028138377778822985810646918856559754036861435944352980861583361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F03AtanP3 * (q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (5158456887770167281028138377778822985810646918856559754036861435944352980861583361) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5158456887770167281028138377778822985810646918856559754036861435944352980861583361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5158456887770167281028138377778822985810646918856559754036861435944352980861583361 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F03AtanP3 * (q11EdgeS004G034082F03AtanDown ^ 2)) = q11EdgeS004G034082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03AtanDown ^ 2) 3 q11EdgeS004G034082F03AtanP3 q11EdgeS004G034082F03AtanP4 q11EdgeS004G034082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1c6f7083e0d614ee : q11EdgeS004G034082F03AtanP5 = N3.frac (1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanP5_exact : (q11EdgeS004G034082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G034082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G034082F03AtanP5 = N3.frac (1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1c6f7083e0d614ee
  have hBridge2 : q11EdgeS004G034082F03AtanP4 = N3.frac (5158456887770167281028138377778822985810646918856559754036861435944352980861583361) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0ef9b7ac6a492bf
  have hBridge3 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge10 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5158456887770167281028138377778822985810646918856559754036861435944352980861583361 : Int) * (267997011609868861441 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F03AtanP4 * (q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F03AtanP4 * (q11EdgeS004G034082F03AtanDown ^ 2)) = q11EdgeS004G034082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03AtanDown ^ 2) 4 q11EdgeS004G034082F03AtanP4 q11EdgeS004G034082F03AtanP5 q11EdgeS004G034082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c45a8c016ffd6403 : q11EdgeS004G034082F03AtanP6 = N3.frac (370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanP6_exact : (q11EdgeS004G034082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G034082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G034082F03AtanP6 = N3.frac (370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c45a8c016ffd6403
  have hBridge2 : q11EdgeS004G034082F03AtanP5 = N3.frac (1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1c6f7083e0d614ee
  have hBridge3 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16370614271 : Int) * (-16370614271 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (267997011609868861441 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G034082F03AtanDown ^ 2) = (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanDown) := pow_two q11EdgeS004G034082F03AtanDown
  have hBridge10 : (q11EdgeS004G034082F03AtanDown ^ 2) = N3.frac (267997011609868861441) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1382451030440749515222414329105854811635116295107336886643478859442898248684307450546802278589580083201 : Int) * (267997011609868861441 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G034082F03AtanP5 * (q11EdgeS004G034082F03AtanDown ^ 2)) = N3.frac (370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G034082F03AtanP5 * (q11EdgeS004G034082F03AtanDown ^ 2)) = q11EdgeS004G034082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G034082F03AtanDown ^ 2) 5 q11EdgeS004G034082F03AtanP5 q11EdgeS004G034082F03AtanP6 q11EdgeS004G034082F03AtanP5_exact hBridge19
def q11EdgeS004G034082F03AtanSeries : QI := ⟨((-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949 : Rat) / (4095 * 2 ^ 494)), ((-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS004G034082F03AtanShifted : QI := ⟨((3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131 : Rat) / (390529632568359375 * 2 ^ 494)), ((3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS004G034082F03AtanPositive : QI := ⟨((27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563 : Rat) / (390529632568359375 * 2 ^ 494)), ((27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS004G034082F03AtanValue : QI := ⟨((761578569397 : Rat) / 549755813888), ((380789284699 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ecb906ebef8df95c : q11EdgeS004G034082F03AtanSeries.lo = N3.frac (-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_edc3ed0e7ba91128 : q11EdgeS004G034082F03AtanSeries.hi = N3.frac (-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanSeries_exact : atser q11EdgeS004G034082F03AtanRatio = q11EdgeS004G034082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G034082F03AtanRatio q11EdgeS004G034082F03AtanDown q11EdgeS004G034082F03AtanUp q11EdgeS004G034082F03AtanH0 q11EdgeS004G034082F03AtanP6 q11EdgeS004G034082F03AtanSeries
    q11EdgeS004G034082F03AtanDown_exact q11EdgeS004G034082F03AtanUp_exact q11EdgeS004G034082F03AtanH0_exact q11EdgeS004G034082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F03AtanDown = N3.frac (-16370614271) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G034082F03AtanUp = N3.frac (-65482457083) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G034082F03AtanH0 = N3.frac (774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aa6356e0b04d35c7
  have hBridge7 : q11EdgeS004G034082F03AtanP6 = N3.frac (370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c45a8c016ffd6403
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-16370614271 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16370614270 rfl
  have hBridge11 : q11EdgeS004G034082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-16370614271 : Int) * (774811799027765617160848329206210410951770067287847164222215095961607278331837484489897394304183065470435994340142703 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (-12684145094503123737536506160569694255355821756253061051483075065180722578756647797243055438521773406586846817536815361908314513 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanH0) = N3.frac (-12684145094503123737536506160569694255355821756253061051483075065180722578756647797243055438521773406586846817536815361908314513) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G034082F03AtanDown) = N3.frac (16370614271) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16370614271) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16370614271 : Int) * (370492744855104718612143179663305916893130731265120104221235862915265987920322705829884787378568476569771008879083920752641 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6065193816226939133711390450891432818129425931117441062693171158697653045609348498984046798545393782083822405157998946479817815539711 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G034082F03AtanDown) * q11EdgeS004G034082F03AtanP6) = N3.frac (6065193816226939133711390450891432818129425931117441062693171158697653045609348498984046798545393782083822405157998946479817815539711) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6065193816226939133711390450891432818129425931117441062693171158697653045609348498984046798545393782083822405157998946479817815539711 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6065193816226939133711390450891432818129425931117441062693171158697653045609348498984046798545393782083822405157998946479817815539711 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G034082F03AtanDown) * q11EdgeS004G034082F03AtanP6) / (13 : Rat)) = N3.frac (6065193816226939133711390450891432818129425931117441062693171158697653045609348498984046798545393782083822405157998946479817815539711) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-12684145094503123737536506160569694255355821756253061051483075065180722578756647797243055438521773406586846817536815361908314513 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6065193816226939133711390450891432818129425931117441062693171158697653045609348498984046798545393782083822405157998946479817815539711 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanH0) - (((-q11EdgeS004G034082F03AtanDown) * q11EdgeS004G034082F03AtanP6) / (13 : Rat))) = N3.frac (-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-12684145094503123737536506160569694255355821756253061051483075065180722578756647797243055438521773406586846817536815361908314513 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6065193816226939133711390450891432818129425931117441062693171158697653045609348498984046798545393782083822405157998946479817815539711 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-12459029784892489940633797717674075133874755819378656626847639409143938164710522871153679501196695249726843078207620315425316603674688102812937244361019 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanH0) + (((-q11EdgeS004G034082F03AtanDown) * q11EdgeS004G034082F03AtanP6) / (13 : Rat))) = N3.frac (-12459029784892489940633797717674075133874755819378656626847639409143938164710522871153679501196695249726843078207620315425316603674688102812937244361019) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-65482457083 : Int) * 274877906944 - (-16370614271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G034082F03AtanUp - q11EdgeS004G034082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-12459029784892489940633797717674075133874755819378656626847639409143938164710522871153679501196695249726843078207620315425316603674688102812937244361019 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanH0) + (((-q11EdgeS004G034082F03AtanDown) * q11EdgeS004G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F03AtanUp - q11EdgeS004G034082F03AtanDown)) = N3.frac (-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G034082F03AtanSeries.lo = N3.frac (-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ecb906ebef8df95c
  have hBridge53 : q11EdgeS004G034082F03AtanSeries.hi = N3.frac (-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_edc3ed0e7ba91128
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanH0) - (((-q11EdgeS004G034082F03AtanDown) * q11EdgeS004G034082F03AtanP6) / (13 : Rat))) = q11EdgeS004G034082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G034082F03AtanDown * q11EdgeS004G034082F03AtanH0) + (((-q11EdgeS004G034082F03AtanDown) * q11EdgeS004G034082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G034082F03AtanUp - q11EdgeS004G034082F03AtanDown)) = q11EdgeS004G034082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_947ded0ee7bf7803 : q11EdgeS004G034082F03AtanShifted.lo = N3.frac (3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3920b9a521a156d : q11EdgeS004G034082F03AtanShifted.hi = N3.frac (3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanShifted_exact : atanS q11EdgeS004G034082F03AtanReduced = q11EdgeS004G034082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G034082F03AtanReduced q11EdgeS004G034082F03AtanRatio q11EdgeS004G034082F03AtanIndex q11EdgeS004G034082F03AtanSeries q11EdgeS004G034082F03AtanShifted
    q11EdgeS004G034082F03AtanIndex_exact q11EdgeS004G034082F03AtanRatio_exact q11EdgeS004G034082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G034082F03AtanSeries.lo = N3.frac (-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ecb906ebef8df95c
  have hBridge9 : q11EdgeS004G034082F03AtanSeries.hi = N3.frac (-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_edc3ed0e7ba91128
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-12459029784892493761705901940645729372050739880981332048385976013131807661408352850675098235086249609676326161805703028233431853214024385098161034378949 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G034082F03AtanSeries.lo) = N3.frac (3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-12459029784702000047770405063798908350303467591015254299038707091905365213309260926524920173451367099155779922945455673762746363761867354418109915316539 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G034082F03AtanSeries.hi) = N3.frac (3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G034082F03AtanShifted.lo = N3.frac (3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_947ded0ee7bf7803
  have hBridge21 : q11EdgeS004G034082F03AtanShifted.hi = N3.frac (3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3920b9a521a156d
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G034082F03AtanSeries.lo) = q11EdgeS004G034082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G034082F03AtanSeries.hi) = q11EdgeS004G034082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G034082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e326c25ca87a2c5b : q11EdgeS004G034082F03AtanPositive.lo = N3.frac (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a747bb012bd265bd : q11EdgeS004G034082F03AtanPositive.hi = N3.frac (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G034082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G034082F03AtanPositive_exact : atanP q11EdgeS004G034082F03AtanMagnitude = q11EdgeS004G034082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G034082F03AtanMagnitude q11EdgeS004G034082F03AtanReduced q11EdgeS004G034082F03AtanShifted q11EdgeS004G034082F03AtanPositive
    q11EdgeS004G034082F03AtanReduced_exact q11EdgeS004G034082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F03AtanMagnitude = N3.frac (467499260248782389263) (87726297830000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt7 : (1 : Int) * 87726297830000000000 < (467499260248782389263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 379772962418782389262 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G034082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G034082F03AtanShifted.lo = N3.frac (3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_947ded0ee7bf7803
  have hBridge24 : q11EdgeS004G034082F03AtanShifted.hi = N3.frac (3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f3920b9a521a156d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3705094821845237737141114485543919287957840261137448173389951077586785745237715667985845339885678213942370216822132834829248416925467220899923515684306386214793687477 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F03AtanShifted.hi) = N3.frac (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3705094821827070840859453587220761936781051677479040525460044963670768604336313970215609307076082800022371598840453118520550905270460265417725573917470575420698349131 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F03AtanShifted.lo) = N3.frac (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G034082F03AtanPositive.lo = N3.frac (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e326c25ca87a2c5b
  have hBridge46 : q11EdgeS004G034082F03AtanPositive.hi = N3.frac (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a747bb012bd265bd
  have hInt47 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G034082F03AtanShifted.hi) = q11EdgeS004G034082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G034082F03AtanShifted.lo) = q11EdgeS004G034082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G034082F03AtanValue_exact : atanI q11EdgeS004G034082F03AtanArgument = q11EdgeS004G034082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G034082F03AtanArgument q11EdgeS004G034082F03AtanMagnitude q11EdgeS004G034082F03AtanPositive q11EdgeS004G034082F03AtanValue
    q11EdgeS004G034082F03AtanMagnitude_exact q11EdgeS004G034082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F03AtanArgument = N3.frac (467499260248782389263) (87726297830000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (87726297830000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87726297829999999999 rfl
  have hInt7 : (0 : Int) * 87726297830000000000 ≤ (467499260248782389263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 467499260248782389263 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G034082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G034082F03AtanPositive.lo = N3.frac (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e326c25ca87a2c5b
  have hBridge10 : q11EdgeS004G034082F03AtanPositive.hi = N3.frac (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a747bb012bd265bd
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1523157138794 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13662223905390349328608988031011638144440955264520862638401946074765218085440859467967078736394055058444282301844257088006720739772622195222520356810695045743418277888 rfl
  have hInt13 : (27670482652960877199239066810578965539527884770427988490410773892993197622173807918808354857924645663130339075348344477446016625774720634797708011363792308174025215563 : Int) * 1099511627776 < ((1523157138794 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6312089084522132214371700493993074389997340663937038709673441034087746399663734617021442344926256850773672827752868100675872167112823942791945691189304954256581722111 rfl
  have hBridge14 : (rdn q11EdgeS004G034082F03AtanPositive.lo) = N3.frac (1523157138794) 1099511627776 := root129_rdn_cert (1523157138794 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1523157138796 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13662624727574550824003337819689475111777885243697555423632753080685950459819722867487703626243263147920314870286387964068877952212846299728396495816503265247178522623 rfl
  have hInt17 : (27670482652979044095620599273851685298419576796711419701012871486551504269815586552122855713159764047475280298736625753300803913077713216223318917665055349658192884149 : Int) * 1099511627776 ≤ (1523157138796 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6311688262337930718977350705315237422660410684760345924442634028167014025284871217500817455077048761297640259310737224613714954672599838286069552183496734752821477376 rfl
  have hBridge18 : (rup q11EdgeS004G034082F03AtanPositive.hi) = N3.frac (1523157138796) 1099511627776 := root129_rup_cert (1523157138796 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G034082F03AtanValue.lo = N3.frac (761578569397) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G034082F03AtanValue.hi = N3.frac (380789284699) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1523157138794 : Int) * 549755813888 = (761578569397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G034082F03AtanPositive.lo) = q11EdgeS004G034082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1523157138796 : Int) * 274877906944 = (380789284699 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G034082F03AtanPositive.hi) = q11EdgeS004G034082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G034082F03 : EV := ⟨⟨((340400326345 : Rat) / 68719476736), ((680800652691 : Rat) / 137438953472)⟩, ⟨((1846816866441 : Rat) / 1099511627776), ((923408433221 : Rat) / 549755813888)⟩, ⟨((761578569397 : Rat) / 549755813888), ((380789284699 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G034082F03AtU_exact : edge q11EdgeS004G034082F03U q11EdgeS004G034082Y = q11EdgeS004G034082F03 := by
  refine q11Edge082_exact q11EdgeS004G034082F03U q11EdgeS004G034082Y q11EdgeS004G034082F03LogArgument q11EdgeS004G034082F03AtanArgument q11EdgeS004G034082F03LogValue q11EdgeS004G034082F03AtanValue q11EdgeS004G034082F03
    q11EdgeS004G034082F03LogArgument_exact q11EdgeS004G034082F03AtanArgument_exact q11EdgeS004G034082F03LogValue_exact q11EdgeS004G034082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G034082F03U = N3.frac (1402497780746347167789) (266039101064644805000) := rfl
  have hBridge5 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := rfl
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
  have hInt17 : 0 < (266039101064644805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266039101064644804999 rfl
  have hInt18 : (0 : Int) * 266039101064644805000 ≤ (1402497780746347167789 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1402497780746347167789 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G034082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (53207820212928961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53207820212928960 rfl
  have hInt22 : (0 : Int) * 53207820212928961 ≤ (52635778698000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52635778698000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G034082F03LogValue.lo = N3.frac (1846816866441) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G034082F03LogValue.hi = N3.frac (923408433221) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1846816866441 : Int) * (1099511627776 : Int) = (1846816866441 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.lo) = N3.frac (1846816866441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (923408433221 : Int) * (549755813888 : Int) = (923408433221 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.hi) = N3.frac (923408433221) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G034082F03AtanValue.lo = N3.frac (761578569397) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G034082F03AtanValue.hi = N3.frac (380789284699) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1846816866441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (747305238665 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.lo) - (1 : Rat)) = N3.frac (747305238665) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1402497780746347167789 : Int) * (747305238665 : Int) * (58502617012730276829762420736000 : Int) = (209618787753556362410301089072337 : Int) * 266039101064644805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.lo) - (1 : Rat))) = N3.frac (209618787753556362410301089072337) (58502617012730276829762420736000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52635778698000000 : Int) * (761578569397 : Int) * (228525847705977643866259456 : Int) = (313174070624374432071140625 : Int) * 53207820212928961 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G034082Y * q11EdgeS004G034082F03AtanValue.lo) = N3.frac (313174070624374432071140625) (228525847705977643866259456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (228525847705977643866259456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (58502617012730276829762420736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((209618787753556362410301089072337 : Int) * 228525847705977643866259456 + (313174070624374432071140625 : Int) * 58502617012730276829762420736000) * (58502617012730276829762420736000 : Int) = (289791349833396217020513089072337 : Int) * 58502617012730276829762420736000 * 228525847705977643866259456 := rfl
  have hBridge57 : ((q11EdgeS004G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F03AtanValue.lo)) = N3.frac (289791349833396217020513089072337) (58502617012730276829762420736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((923408433221 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (373652619333 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.hi) - (1 : Rat)) = N3.frac (373652619333) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (266039101064644805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1402497780746347167789 : Int) * (373652619333 : Int) * (146256542531825692074406051840000 : Int) = (524046969384592154916125896264737 : Int) * 266039101064644805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS004G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.hi) - (1 : Rat))) = N3.frac (524046969384592154916125896264737) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53207820212928961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (114262923852988821933129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52635778698000000 : Int) * (380789284699 : Int) * (114262923852988821933129728 : Int) = (156587035312392824546109375 : Int) * 53207820212928961 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G034082Y * q11EdgeS004G034082F03AtanValue.hi) = N3.frac (156587035312392824546109375) (114262923852988821933129728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (114262923852988821933129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (146256542531825692074406051840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((524046969384592154916125896264737 : Int) * 114262923852988821933129728 + (156587035312392824546109375 : Int) * 146256542531825692074406051840000) * (146256542531825692074406051840000 : Int) = (724478374584454970335145896264737 : Int) * 146256542531825692074406051840000 * 114262923852988821933129728 := rfl
  have hBridge77 : ((q11EdgeS004G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F03AtanValue.hi)) = N3.frac (724478374584454970335145896264737) (146256542531825692074406051840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (58502617012730276829762420736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5446405221520 : Int) * 58502617012730276829762420736000 ≤ (289791349833396217020513089072337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2776945571782911013811243712512 rfl
  have hInt80 : (289791349833396217020513089072337 : Int) * 1099511627776 < ((5446405221520 : Int)+1) * 58502617012730276829762420736000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55725671440947365815951177023487 rfl
  have hBridge81 : (rdn ((q11EdgeS004G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F03AtanValue.lo))) = N3.frac (5446405221520) 1099511627776 := root129_rdn_cert (5446405221520 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (146256542531825692074406051840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5446405221528 : Int)-1) * 146256542531825692074406051840000 < (724478374584454970335145896264737 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43546128714475725902771138854911 rfl
  have hInt84 : (724478374584454970335145896264737 : Int) * 1099511627776 ≤ (5446405221528 : Int) * 146256542531825692074406051840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102710413817349966171634912985088 rfl
  have hBridge85 : (rup ((q11EdgeS004G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F03AtanValue.hi))) = N3.frac (5446405221528) 1099511627776 := root129_rup_cert (5446405221528 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G034082F03.g.lo = N3.frac (340400326345) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5446405221520 : Int) * 68719476736 = (340400326345 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F03AtanValue.lo))) = q11EdgeS004G034082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G034082F03.g.hi = N3.frac (680800652691) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5446405221528 : Int) * 137438953472 = (680800652691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G034082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G034082Y * q11EdgeS004G034082F03AtanValue.hi))) = q11EdgeS004G034082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G034082F03.l.lo = N3.frac (1846816866441) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1846816866441 : Int) * 1099511627776 = (1846816866441 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.lo) = q11EdgeS004G034082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G034082F03.l.hi = N3.frac (923408433221) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (923408433221 : Int) * 549755813888 = (923408433221 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G034082F03LogValue.hi) = q11EdgeS004G034082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G034082F03.a.lo = N3.frac (761578569397) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (761578569397 : Int) * 549755813888 = (761578569397 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G034082F03AtanValue.lo = q11EdgeS004G034082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G034082F03.a.hi = N3.frac (380789284699) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (380789284699 : Int) * 274877906944 = (380789284699 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G034082F03AtanValue.hi = q11EdgeS004G034082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G034082F03_exact : edge (q11EdgeS004G034082X + frequencyEdge 3) q11EdgeS004G034082Y = q11EdgeS004G034082F03 := by
  rw [q11EdgeS004G034082F03U_exact]
  exact q11EdgeS004G034082F03AtU_exact

end Li2Lean.P0.Q11Data
end
