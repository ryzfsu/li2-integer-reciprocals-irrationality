/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G011.Coordinates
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
def q11EdgeS002G011082P02U : Rat := ((148686492523906155061 : Rat) / 78511046564278445000)
def q11EdgeS002G011082P02LogArgument : Rat := ((22265834526853209802222993834800575913721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082P02AtanArgument : Rat := ((148686492523906155061 : Rat) / 12576226293750000000)
theorem q11EdgeS002G011082P02U_exact : q11EdgeS002G011082X - pinnedEdge 2 = q11EdgeS002G011082P02U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (16 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (148686492523906155061 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 2) = N3.frac (148686492523906155061) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P02U = N3.frac (148686492523906155061) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148686492523906155061 : Int) * 78511046564278445000 = (148686492523906155061 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 2) = q11EdgeS002G011082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P02LogArgument_exact : q11EdgeS002G011082P02U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P02LogArgument := by
  have hBridge1 : q11EdgeS002G011082P02U = N3.frac (148686492523906155061) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148686492523906155061 : Int) * (148686492523906155061 : Int) * (6163984432618298222817103491618025000000 : Int) = (22107673059061600940933931334800575913721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082P02U * q11EdgeS002G011082P02U) = N3.frac (22107673059061600940933931334800575913721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02U ^ 2) = (q11EdgeS002G011082P02U * q11EdgeS002G011082P02U) := pow_two q11EdgeS002G011082P02U
  have hBridge8 : (q11EdgeS002G011082P02U ^ 2) = N3.frac (22107673059061600940933931334800575913721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt10 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2515245258750000 : Int) * (2515245258750000 : Int) * (246559377304731928912684139664721 : Int) = (6326458711664354451562500000000 : Int) * 15702209312855689 * 15702209312855689 := rfl
  have hBridge14 : (q11EdgeS002G011082Y * q11EdgeS002G011082Y) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G011082Y ^ 2) = (q11EdgeS002G011082Y * q11EdgeS002G011082Y) := pow_two q11EdgeS002G011082Y
  have hBridge16 : (q11EdgeS002G011082Y ^ 2) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := hBridge15.trans hBridge14
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22107673059061600940933931334800575913721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (22265834526853209802222993834800575913721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P02U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (22265834526853209802222993834800575913721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P02LogArgument = N3.frac (22265834526853209802222993834800575913721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22265834526853209802222993834800575913721 : Int) * 6163984432618298222817103491618025000000 = (22265834526853209802222993834800575913721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082P02U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P02AtanArgument_exact : q11EdgeS002G011082P02U / q11EdgeS002G011082Y = q11EdgeS002G011082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P02U = N3.frac (148686492523906155061) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148686492523906155061 : Int) * 15702209312855689 * (12576226293750000000 : Int) = (148686492523906155061 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P02U / q11EdgeS002G011082Y) = N3.frac (148686492523906155061) (12576226293750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P02AtanArgument = N3.frac (148686492523906155061) (12576226293750000000) := rfl
  have hInt10 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148686492523906155061 : Int) * 12576226293750000000 = (148686492523906155061 : Int) * 12576226293750000000 := rfl
  have hBridge13 : (q11EdgeS002G011082P02U / q11EdgeS002G011082Y) = q11EdgeS002G011082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P02LogK : Int := 2
def q11EdgeS002G011082P02LogDown : Rat := ((496463452983 : Rat) / 549755813888)
def q11EdgeS002G011082P02LogUp : Rat := ((992926905967 : Rat) / 1099511627776)
def q11EdgeS002G011082P02LogY : Rat := ((-53292360905 : Rat) / 1046219266871)
theorem q11EdgeS002G011082P02LogK_exact : logRed q11EdgeS002G011082P02LogArgument = q11EdgeS002G011082P02LogK := by
  have hBridge1 : q11EdgeS002G011082P02LogArgument = N3.frac (22265834526853209802222993834800575913721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (730526648526906795974526781711567836681 : Int) * 22265834526853209802222993834800575913721 + (-2638842724436843468700178741566328568675 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P02LogArgument.num = (22265834526853209802222993834800575913721 : Int) ∧ q11EdgeS002G011082P02LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (730526648526906795974526781711567836681) (-2638842724436843468700178741566328568675) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22265834526853209802222993834800575913721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22265834526853209802222993834800575913721 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22265834526853209802222993834800575913721 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6163984432618298222817103491618025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6163984432618298222817103491618025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6163984432618298222817103491618025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24655937730473192891268413966472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22265834526853209802222993834800575913721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (22265834526853209802222993834800575913721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P02LogArgument / pow2z (2 : Int)) = N3.frac (22265834526853209802222993834800575913721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24655937730473192891268413966472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24655937730473192891268413966472099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22265834526853209802222993834800575913721 : Int) * 3 ≤ (4 : Int) * 24655937730473192891268413966472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31826247341333142158404674361486672258837 rfl
  have hBridge42 : (q11EdgeS002G011082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24655937730473192891268413966472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24655937730473192891268413966472099999999 rfl
  have hInt45 : (2 : Int) * 24655937730473192891268413966472100000000 ≤ (22265834526853209802222993834800575913721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17485628119613243624132153571457527741163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G011082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22265834526853209802222993834800575913721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G011082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G011082P02LogDown_exact : rdn (q11EdgeS002G011082P02LogArgument / pow2z q11EdgeS002G011082P02LogK) = q11EdgeS002G011082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogArgument = N3.frac (22265834526853209802222993834800575913721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24655937730473192891268413966472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22265834526853209802222993834800575913721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (22265834526853209802222993834800575913721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P02LogArgument / pow2z q11EdgeS002G011082P02LogK) = N3.frac (22265834526853209802222993834800575913721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24655937730473192891268413966472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (992926905966 : Int) * 24655937730473192891268413966472100000000 ≤ (22265834526853209802222993834800575913721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2328042020390837684389745775086643114496 rfl
  have hInt18 : (22265834526853209802222993834800575913721 : Int) * 1099511627776 < ((992926905966 : Int)+1) * 24655937730473192891268413966472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22327895710082355206878668191385456885503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P02LogArgument / pow2z q11EdgeS002G011082P02LogK)) = N3.frac (992926905966) 1099511627776 := root129_rdn_cert (992926905966 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P02LogDown = N3.frac (496463452983) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992926905966 : Int) * 549755813888 = (496463452983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P02LogArgument / pow2z q11EdgeS002G011082P02LogK)) = q11EdgeS002G011082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P02LogUp_exact : rup (q11EdgeS002G011082P02LogArgument / pow2z q11EdgeS002G011082P02LogK) = q11EdgeS002G011082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogArgument = N3.frac (22265834526853209802222993834800575913721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24655937730473192891268413966472100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22265834526853209802222993834800575913721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (22265834526853209802222993834800575913721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P02LogArgument / pow2z q11EdgeS002G011082P02LogK) = N3.frac (22265834526853209802222993834800575913721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24655937730473192891268413966472100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((992926905967 : Int)-1) * 24655937730473192891268413966472100000000 < (22265834526853209802222993834800575913721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2328042020390837684389745775086643114495 rfl
  have hInt18 : (22265834526853209802222993834800575913721 : Int) * 1099511627776 ≤ (992926905967 : Int) * 24655937730473192891268413966472100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22327895710082355206878668191385456885504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P02LogArgument / pow2z q11EdgeS002G011082P02LogK)) = N3.frac (992926905967) 1099511627776 := root129_rup_cert (992926905967 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P02LogUp = N3.frac (992926905967) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992926905967 : Int) * 1099511627776 = (992926905967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P02LogArgument / pow2z q11EdgeS002G011082P02LogK)) = q11EdgeS002G011082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P02LogY_exact : logCoordinate q11EdgeS002G011082P02LogDown = q11EdgeS002G011082P02LogY := by
  have hBridge1 : q11EdgeS002G011082P02LogDown = N3.frac (496463452983) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((496463452983 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-53292360905 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P02LogDown - (1 : Rat)) = N3.frac (-53292360905) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((496463452983 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1046219266871 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P02LogDown + (1 : Rat)) = N3.frac (1046219266871) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53292360905 : Int) * 549755813888 * (1046219266871 : Int) = (-53292360905 : Int) * 549755813888 * (1046219266871 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P02LogDown - (1 : Rat)) / (q11EdgeS002G011082P02LogDown + (1 : Rat))) = N3.frac (-53292360905) (1046219266871) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P02LogDown = ((q11EdgeS002G011082P02LogDown - (1 : Rat)) / (q11EdgeS002G011082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P02LogDown = N3.frac (-53292360905) (1046219266871) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt23 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53292360905 : Int) * 1046219266871 = (-53292360905 : Int) * 1046219266871 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P02LogDown = q11EdgeS002G011082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P02LogH0 : Rat := ((155681989408677453491992357717397642761635787566183864706198312631478075625689189912136723304117324237197228654855597258724 : Rat) / 155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899)
def q11EdgeS002G011082P02LogH1 : Rat := ((47443037964831589228513547491079594932677724359127969943965800752442657554362044102141309693116033 : Rat) / 142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939)
def q11EdgeS002G011082P02LogH2 : Rat := ((130070034045906302073754447145950566408786444776397374201914953911034649504 : Rat) / 649144647629910793719745079626509137983264131304136262593605188976077536895)
def q11EdgeS002G011082P02LogH3 : Rat := ((118851171547915058159341016044770650964205102973519 : Rat) / 830279067785747885126418192122010320918149348120533)
def q11EdgeS002G011082P02LogH4 : Rat := ((12065882979670478851208276 : Rat) / 108362900682837179094933459)
def q11EdgeS002G011082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P02LogP1 : Rat := ((2840075730828772419025 : Rat) / 1094574754372092718130641)
def q11EdgeS002G011082P02LogP2 : Rat := ((8066030156842585766619449249036550181950625 : Rat) / 1198093892908727106964528415760476653561543070881)
def q11EdgeS002G011082P02LogP3 : Rat := ((22908136492581624591234371920092667105422295465767273374360640625 : Rat) / 1311403328545274330746959756821230581784371982432598510290111492880964721)
def q11EdgeS002G011082P02LogP4 : Rat := ((65060842491094028741847662411790420424020946472339559446129091938461873793529937890625 : Rat) / 1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161)
def q11EdgeS002G011082P02LogP5 : Rat := ((184777719786229523992792486592073203317819311503858305126994373394735417989593081213169517050621287119140625 : Rat) / 1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201)
def q11EdgeS002G011082P02LogP6 : Rat := ((524782717562749937110539684579878420904051490231007540433023945885881457069567676096521261943732481301867295024420499160400390625 : Rat) / 1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841)
theorem q11EdgeS002G011082P02LogH6_exact : hsum (q11EdgeS002G011082P02LogY ^ 2) 6 0 = q11EdgeS002G011082P02LogH6 := by
  have hBridge1 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt2 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge6 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge8 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P02LogH5_exact : hsum (q11EdgeS002G011082P02LogY ^ 2) 5 1 = q11EdgeS002G011082P02LogH5 := by
  have hBridge1 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt2 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge6 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge8 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2840075730828772419025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1094574754372092718130641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH6)) = q11EdgeS002G011082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 5 0 q11EdgeS002G011082P02LogH6 q11EdgeS002G011082P02LogH5 q11EdgeS002G011082P02LogH6_exact hBridge32
theorem q11EdgeS002G011082P02LogH4_exact : hsum (q11EdgeS002G011082P02LogY ^ 2) 4 2 = q11EdgeS002G011082P02LogH4 := by
  have hBridge1 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt2 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge6 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge8 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogH4 = N3.frac (12065882979670478851208276) (108362900682837179094933459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12040322298093019899437051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2840075730828772419025 : Int) * (1 : Int) * (12040322298093019899437051 : Int) = (2840075730828772419025 : Int) * 1094574754372092718130641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH5) = N3.frac (2840075730828772419025) (12040322298093019899437051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12040322298093019899437051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108362900682837179094933459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12040322298093019899437051 + (2840075730828772419025 : Int) * 9) * (108362900682837179094933459 : Int) = (12065882979670478851208276 : Int) * 9 * 12040322298093019899437051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH5)) = N3.frac (12065882979670478851208276) (108362900682837179094933459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108362900682837179094933459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108362900682837179094933459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12065882979670478851208276 : Int) * 108362900682837179094933459 = (12065882979670478851208276 : Int) * 108362900682837179094933459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH5)) = q11EdgeS002G011082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 4 1 q11EdgeS002G011082P02LogH5 q11EdgeS002G011082P02LogH4 q11EdgeS002G011082P02LogH5_exact hBridge32
theorem q11EdgeS002G011082P02LogH3_exact : hsum (q11EdgeS002G011082P02LogY ^ 2) 3 3 = q11EdgeS002G011082P02LogH3 := by
  have hBridge1 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt2 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge6 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge8 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogH3 = N3.frac (118851171547915058159341016044770650964205102973519) (830279067785747885126418192122010320918149348120533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P02LogH4 = N3.frac (12065882979670478851208276) (108362900682837179094933459) := rfl
  have hInt19 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108362900682837179094933459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118611295397963983589488313160287188702592764017219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2840075730828772419025 : Int) * (12065882979670478851208276 : Int) * (118611295397963983589488313160287188702592764017219 : Int) = (34268021421582081407528983497637465944619850900 : Int) * 1094574754372092718130641 * 108362900682837179094933459 := rfl
  have hBridge23 : ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH4) = N3.frac (34268021421582081407528983497637465944619850900) (118611295397963983589488313160287188702592764017219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118611295397963983589488313160287188702592764017219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (830279067785747885126418192122010320918149348120533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118611295397963983589488313160287188702592764017219 + (34268021421582081407528983497637465944619850900 : Int) * 7) * (830279067785747885126418192122010320918149348120533 : Int) = (118851171547915058159341016044770650964205102973519 : Int) * 7 * 118611295397963983589488313160287188702592764017219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH4)) = N3.frac (118851171547915058159341016044770650964205102973519) (830279067785747885126418192122010320918149348120533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (830279067785747885126418192122010320918149348120533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (830279067785747885126418192122010320918149348120533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118851171547915058159341016044770650964205102973519 : Int) * 830279067785747885126418192122010320918149348120533 = (118851171547915058159341016044770650964205102973519 : Int) * 830279067785747885126418192122010320918149348120533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH4)) = q11EdgeS002G011082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 3 2 q11EdgeS002G011082P02LogH4 q11EdgeS002G011082P02LogH3 q11EdgeS002G011082P02LogH4_exact hBridge32
theorem q11EdgeS002G011082P02LogH2_exact : hsum (q11EdgeS002G011082P02LogY ^ 2) 2 4 = q11EdgeS002G011082P02LogH2 := by
  have hBridge1 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt2 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge6 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge8 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogH2 = N3.frac (130070034045906302073754447145950566408786444776397374201914953911034649504) (649144647629910793719745079626509137983264131304136262593605188976077536895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P02LogH3 = N3.frac (118851171547915058159341016044770650964205102973519) (830279067785747885126418192122010320918149348120533) := rfl
  have hInt19 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (830279067785747885126418192122010320918149348120533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129828929525982158743949015925301827596652826260827252518721037795215507379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2840075730828772419025 : Int) * (118851171547915058159341016044770650964205102973519 : Int) * (129828929525982158743949015925301827596652826260827252518721037795215507379 : Int) = (48220903984828665961086244129747762426723703114024336638783223163828425 : Int) * 1094574754372092718130641 * 830279067785747885126418192122010320918149348120533 := rfl
  have hBridge23 : ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH3) = N3.frac (48220903984828665961086244129747762426723703114024336638783223163828425) (129828929525982158743949015925301827596652826260827252518721037795215507379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129828929525982158743949015925301827596652826260827252518721037795215507379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649144647629910793719745079626509137983264131304136262593605188976077536895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129828929525982158743949015925301827596652826260827252518721037795215507379 + (48220903984828665961086244129747762426723703114024336638783223163828425 : Int) * 5) * (649144647629910793719745079626509137983264131304136262593605188976077536895 : Int) = (130070034045906302073754447145950566408786444776397374201914953911034649504 : Int) * 5 * 129828929525982158743949015925301827596652826260827252518721037795215507379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH3)) = N3.frac (130070034045906302073754447145950566408786444776397374201914953911034649504) (649144647629910793719745079626509137983264131304136262593605188976077536895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649144647629910793719745079626509137983264131304136262593605188976077536895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649144647629910793719745079626509137983264131304136262593605188976077536895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (130070034045906302073754447145950566408786444776397374201914953911034649504 : Int) * 649144647629910793719745079626509137983264131304136262593605188976077536895 = (130070034045906302073754447145950566408786444776397374201914953911034649504 : Int) * 649144647629910793719745079626509137983264131304136262593605188976077536895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH3)) = q11EdgeS002G011082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 2 3 q11EdgeS002G011082P02LogH3 q11EdgeS002G011082P02LogH2 q11EdgeS002G011082P02LogH3_exact hBridge32
theorem q11EdgeS002G011082P02LogH1_exact : hsum (q11EdgeS002G011082P02LogY ^ 2) 1 5 = q11EdgeS002G011082P02LogH1 := by
  have hBridge1 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt2 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge6 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge8 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogH1 = N3.frac (47443037964831589228513547491079594932677724359127969943965800752442657554362044102141309693116033) (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P02LogH2 = N3.frac (130070034045906302073754447145950566408786444776397374201914953911034649504) (649144647629910793719745079626509137983264131304136262593605188976077536895) := rfl
  have hInt19 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649144647629910793719745079626509137983264131304136262593605188976077536895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2840075730828772419025 : Int) * (130070034045906302073754447145950566408786444776397374201914953911034649504 : Int) * (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 : Int) = (73881749400370130226521709837387963712469719743622061631710241433755454477107301806004619282720 : Int) * 1094574754372092718130641 * 649144647629910793719745079626509137983264131304136262593605188976077536895 := rfl
  have hBridge23 : ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH2) = N3.frac (73881749400370130226521709837387963712469719743622061631710241433755454477107301806004619282720) (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 + (73881749400370130226521709837387963712469719743622061631710241433755454477107301806004619282720 : Int) * 3) * (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 : Int) = (47443037964831589228513547491079594932677724359127969943965800752442657554362044102141309693116033 : Int) * 3 * 142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH2)) = N3.frac (47443037964831589228513547491079594932677724359127969943965800752442657554362044102141309693116033) (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47443037964831589228513547491079594932677724359127969943965800752442657554362044102141309693116033 : Int) * 142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 = (47443037964831589228513547491079594932677724359127969943965800752442657554362044102141309693116033 : Int) * 142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH2)) = q11EdgeS002G011082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 1 4 q11EdgeS002G011082P02LogH2 q11EdgeS002G011082P02LogH1 q11EdgeS002G011082P02LogH2_exact hBridge32
theorem q11EdgeS002G011082P02LogH0_exact : hsum (q11EdgeS002G011082P02LogY ^ 2) 0 6 = q11EdgeS002G011082P02LogH0 := by
  have hBridge1 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt2 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge6 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge8 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P02LogH0 = N3.frac (155681989408677453491992357717397642761635787566183864706198312631478075625689189912136723304117324237197228654855597258724) (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P02LogH1 = N3.frac (47443037964831589228513547491079594932677724359127969943965800752442657554362044102141309693116033) (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939) := rfl
  have hInt19 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2840075730828772419025 : Int) * (47443037964831589228513547491079594932677724359127969943965800752442657554362044102141309693116033 : Int) * (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 : Int) = (134741820720706271445239139287267855325695244365161601039873386157026160328317863566609496421007980813924545059421727825 : Int) * 1094574754372092718130641 * 142107468646293657294861077343726620906895763918153043647002271533026706299654810401005915221499939 := rfl
  have hBridge23 : ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH1) = N3.frac (134741820720706271445239139287267855325695244365161601039873386157026160328317863566609496421007980813924545059421727825) (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 + (134741820720706271445239139287267855325695244365161601039873386157026160328317863566609496421007980813924545059421727825 : Int) * 1) * (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 : Int) = (155681989408677453491992357717397642761635787566183864706198312631478075625689189912136723304117324237197228654855597258724 : Int) * 1 * 155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH1)) = N3.frac (155681989408677453491992357717397642761635787566183864706198312631478075625689189912136723304117324237197228654855597258724) (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (155681989408677453491992357717397642761635787566183864706198312631478075625689189912136723304117324237197228654855597258724 : Int) * 155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 = (155681989408677453491992357717397642761635787566183864706198312631478075625689189912136723304117324237197228654855597258724 : Int) * 155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P02LogY ^ 2) * q11EdgeS002G011082P02LogH1)) = q11EdgeS002G011082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 0 5 q11EdgeS002G011082P02LogH1 q11EdgeS002G011082P02LogH0 q11EdgeS002G011082P02LogH1_exact hBridge32
theorem q11EdgeS002G011082P02LogP0_exact : (q11EdgeS002G011082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P02LogP0 := by
  have hBridge1 : q11EdgeS002G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P02LogP1_exact : (q11EdgeS002G011082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P02LogP1 := by
  have hBridge1 : q11EdgeS002G011082P02LogP1 = N3.frac (2840075730828772419025) (1094574754372092718130641) := rfl
  have hBridge2 : q11EdgeS002G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt4 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge8 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge10 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2840075730828772419025 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1 * 1094574754372092718130641 := rfl
  have hBridge15 : (q11EdgeS002G011082P02LogP0 * (q11EdgeS002G011082P02LogY ^ 2)) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2840075730828772419025 : Int) * 1094574754372092718130641 = (2840075730828772419025 : Int) * 1094574754372092718130641 := rfl
  have hBridge19 : (q11EdgeS002G011082P02LogP0 * (q11EdgeS002G011082P02LogY ^ 2)) = q11EdgeS002G011082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 0 q11EdgeS002G011082P02LogP0 q11EdgeS002G011082P02LogP1 q11EdgeS002G011082P02LogP0_exact hBridge19
theorem q11EdgeS002G011082P02LogP2_exact : (q11EdgeS002G011082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P02LogP2 := by
  have hBridge1 : q11EdgeS002G011082P02LogP2 = N3.frac (8066030156842585766619449249036550181950625) (1198093892908727106964528415760476653561543070881) := rfl
  have hBridge2 : q11EdgeS002G011082P02LogP1 = N3.frac (2840075730828772419025) (1094574754372092718130641) := rfl
  have hBridge3 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt4 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge8 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge10 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge9.trans hBridge8
  have hInt11 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1198093892908727106964528415760476653561543070881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2840075730828772419025 : Int) * (2840075730828772419025 : Int) * (1198093892908727106964528415760476653561543070881 : Int) = (8066030156842585766619449249036550181950625 : Int) * 1094574754372092718130641 * 1094574754372092718130641 := rfl
  have hBridge15 : (q11EdgeS002G011082P02LogP1 * (q11EdgeS002G011082P02LogY ^ 2)) = N3.frac (8066030156842585766619449249036550181950625) (1198093892908727106964528415760476653561543070881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1198093892908727106964528415760476653561543070881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1198093892908727106964528415760476653561543070881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8066030156842585766619449249036550181950625 : Int) * 1198093892908727106964528415760476653561543070881 = (8066030156842585766619449249036550181950625 : Int) * 1198093892908727106964528415760476653561543070881 := rfl
  have hBridge19 : (q11EdgeS002G011082P02LogP1 * (q11EdgeS002G011082P02LogY ^ 2)) = q11EdgeS002G011082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 1 q11EdgeS002G011082P02LogP1 q11EdgeS002G011082P02LogP2 q11EdgeS002G011082P02LogP1_exact hBridge19
theorem q11EdgeS002G011082P02LogP3_exact : (q11EdgeS002G011082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P02LogP3 := by
  have hBridge1 : q11EdgeS002G011082P02LogP3 = N3.frac (22908136492581624591234371920092667105422295465767273374360640625) (1311403328545274330746959756821230581784371982432598510290111492880964721) := rfl
  have hBridge2 : q11EdgeS002G011082P02LogP2 = N3.frac (8066030156842585766619449249036550181950625) (1198093892908727106964528415760476653561543070881) := rfl
  have hBridge3 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt4 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge8 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge10 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge9.trans hBridge8
  have hInt11 : (1198093892908727106964528415760476653561543070881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1311403328545274330746959756821230581784371982432598510290111492880964721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8066030156842585766619449249036550181950625 : Int) * (2840075730828772419025 : Int) * (1311403328545274330746959756821230581784371982432598510290111492880964721 : Int) = (22908136492581624591234371920092667105422295465767273374360640625 : Int) * 1198093892908727106964528415760476653561543070881 * 1094574754372092718130641 := rfl
  have hBridge15 : (q11EdgeS002G011082P02LogP2 * (q11EdgeS002G011082P02LogY ^ 2)) = N3.frac (22908136492581624591234371920092667105422295465767273374360640625) (1311403328545274330746959756821230581784371982432598510290111492880964721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1311403328545274330746959756821230581784371982432598510290111492880964721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1311403328545274330746959756821230581784371982432598510290111492880964721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22908136492581624591234371920092667105422295465767273374360640625 : Int) * 1311403328545274330746959756821230581784371982432598510290111492880964721 = (22908136492581624591234371920092667105422295465767273374360640625 : Int) * 1311403328545274330746959756821230581784371982432598510290111492880964721 := rfl
  have hBridge19 : (q11EdgeS002G011082P02LogP2 * (q11EdgeS002G011082P02LogY ^ 2)) = q11EdgeS002G011082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 2 q11EdgeS002G011082P02LogP2 q11EdgeS002G011082P02LogP3 q11EdgeS002G011082P02LogP2_exact hBridge19
theorem q11EdgeS002G011082P02LogP4_exact : (q11EdgeS002G011082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P02LogP4 := by
  have hBridge1 : q11EdgeS002G011082P02LogP4 = N3.frac (65060842491094028741847662411790420424020946472339559446129091938461873793529937890625) (1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161) := rfl
  have hBridge2 : q11EdgeS002G011082P02LogP3 = N3.frac (22908136492581624591234371920092667105422295465767273374360640625) (1311403328545274330746959756821230581784371982432598510290111492880964721) := rfl
  have hBridge3 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt4 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge8 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge10 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge9.trans hBridge8
  have hInt11 : (1311403328545274330746959756821230581784371982432598510290111492880964721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22908136492581624591234371920092667105422295465767273374360640625 : Int) * (2840075730828772419025 : Int) * (1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161 : Int) = (65060842491094028741847662411790420424020946472339559446129091938461873793529937890625 : Int) * 1311403328545274330746959756821230581784371982432598510290111492880964721 * 1094574754372092718130641 := rfl
  have hBridge15 : (q11EdgeS002G011082P02LogP3 * (q11EdgeS002G011082P02LogY ^ 2)) = N3.frac (65060842491094028741847662411790420424020946472339559446129091938461873793529937890625) (1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65060842491094028741847662411790420424020946472339559446129091938461873793529937890625 : Int) * 1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161 = (65060842491094028741847662411790420424020946472339559446129091938461873793529937890625 : Int) * 1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161 := rfl
  have hBridge19 : (q11EdgeS002G011082P02LogP3 * (q11EdgeS002G011082P02LogY ^ 2)) = q11EdgeS002G011082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 3 q11EdgeS002G011082P02LogP3 q11EdgeS002G011082P02LogP4 q11EdgeS002G011082P02LogP3_exact hBridge19
theorem q11EdgeS002G011082P02LogP5_exact : (q11EdgeS002G011082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P02LogP5 := by
  have hBridge1 : q11EdgeS002G011082P02LogP5 = N3.frac (184777719786229523992792486592073203317819311503858305126994373394735417989593081213169517050621287119140625) (1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201) := rfl
  have hBridge2 : q11EdgeS002G011082P02LogP4 = N3.frac (65060842491094028741847662411790420424020946472339559446129091938461873793529937890625) (1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161) := rfl
  have hBridge3 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt4 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge8 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge10 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge9.trans hBridge8
  have hInt11 : (1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65060842491094028741847662411790420424020946472339559446129091938461873793529937890625 : Int) * (2840075730828772419025 : Int) * (1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201 : Int) = (184777719786229523992792486592073203317819311503858305126994373394735417989593081213169517050621287119140625 : Int) * 1435428976225188457523849266098248696029250140587404481282851227606330366663179903040463790116161 * 1094574754372092718130641 := rfl
  have hBridge15 : (q11EdgeS002G011082P02LogP4 * (q11EdgeS002G011082P02LogY ^ 2)) = N3.frac (184777719786229523992792486592073203317819311503858305126994373394735417989593081213169517050621287119140625) (1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184777719786229523992792486592073203317819311503858305126994373394735417989593081213169517050621287119140625 : Int) * 1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201 = (184777719786229523992792486592073203317819311503858305126994373394735417989593081213169517050621287119140625 : Int) * 1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201 := rfl
  have hBridge19 : (q11EdgeS002G011082P02LogP4 * (q11EdgeS002G011082P02LogY ^ 2)) = q11EdgeS002G011082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 4 q11EdgeS002G011082P02LogP4 q11EdgeS002G011082P02LogP5 q11EdgeS002G011082P02LogP4_exact hBridge19
theorem q11EdgeS002G011082P02LogP6_exact : (q11EdgeS002G011082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P02LogP6 := by
  have hBridge1 : q11EdgeS002G011082P02LogP6 = N3.frac (524782717562749937110539684579878420904051490231007540433023945885881457069567676096521261943732481301867295024420499160400390625) (1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841) := rfl
  have hBridge2 : q11EdgeS002G011082P02LogP5 = N3.frac (184777719786229523992792486592073203317819311503858305126994373394735417989593081213169517050621287119140625) (1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201) := rfl
  have hBridge3 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hInt4 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge8 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge10 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge9.trans hBridge8
  have hInt11 : (1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184777719786229523992792486592073203317819311503858305126994373394735417989593081213169517050621287119140625 : Int) * (2840075730828772419025 : Int) * (1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841 : Int) = (524782717562749937110539684579878420904051490231007540433023945885881457069567676096521261943732481301867295024420499160400390625 : Int) * 1571184319070270173944920389677882574811213053755744475809681204498192418842029010591617311188851679357407112220163389201 * 1094574754372092718130641 := rfl
  have hBridge15 : (q11EdgeS002G011082P02LogP5 * (q11EdgeS002G011082P02LogY ^ 2)) = N3.frac (524782717562749937110539684579878420904051490231007540433023945885881457069567676096521261943732481301867295024420499160400390625) (1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (524782717562749937110539684579878420904051490231007540433023945885881457069567676096521261943732481301867295024420499160400390625 : Int) * 1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841 = (524782717562749937110539684579878420904051490231007540433023945885881457069567676096521261943732481301867295024420499160400390625 : Int) * 1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841 := rfl
  have hBridge19 : (q11EdgeS002G011082P02LogP5 * (q11EdgeS002G011082P02LogY ^ 2)) = q11EdgeS002G011082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02LogY ^ 2) 5 q11EdgeS002G011082P02LogP5 q11EdgeS002G011082P02LogP6 q11EdgeS002G011082P02LogP5_exact hBridge19
def q11EdgeS002G011082P02LogPositive : QI := ⟨((1412135799363 : Rat) / 1099511627776), ((1412135799365 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082P02LogPositive_exact : logPos q11EdgeS002G011082P02LogArgument q11EdgeS002G011082P02LogK = q11EdgeS002G011082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P02LogArgument q11EdgeS002G011082P02LogK q11EdgeS002G011082P02LogDown q11EdgeS002G011082P02LogUp q11EdgeS002G011082P02LogY q11EdgeS002G011082P02LogH0 q11EdgeS002G011082P02LogP6 q11EdgeS002G011082P02LogPositive
    q11EdgeS002G011082P02LogDown_exact q11EdgeS002G011082P02LogUp_exact q11EdgeS002G011082P02LogY_exact q11EdgeS002G011082P02LogH0_exact q11EdgeS002G011082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P02LogDown = N3.frac (496463452983) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G011082P02LogUp = N3.frac (992926905967) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082P02LogY = N3.frac (-53292360905) (1046219266871) := rfl
  have hBridge7 : q11EdgeS002G011082P02LogH0 = N3.frac (155681989408677453491992357717397642761635787566183864706198312631478075625689189912136723304117324237197228654855597258724) (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899) := rfl
  have hBridge8 : q11EdgeS002G011082P02LogP6 = N3.frac (524782717562749937110539684579878420904051490231007540433023945885881457069567676096521261943732481301867295024420499160400390625) (1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (496463452983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 496463452982 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1046219266871 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046219266870 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53292360905 : Int) * 1 < (0 : Int) * 1046219266871 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53292360904 rfl
  have hBridge16 : q11EdgeS002G011082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082P02LogY) = N3.frac (53292360905) (1046219266871) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53292360905) (1046219266871))
  have hInt18 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53292360905 : Int) * (155681989408677453491992357717397642761635787566183864706198312631478075625689189912136723304117324237197228654855597258724 : Int) * (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 : Int) = (-8296660765975626390231609254977417175449355279140982091510412267258749869839111998154675498027144515711618535140372169771248067785220 : Int) * 1046219266871 * 155547247587956747220547118578110374906310092321818703105158439245321049465360872048570113807696316256383304109796175530899 := rfl
  have hBridge22 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0) = N3.frac (-8296660765975626390231609254977417175449355279140982091510412267258749869839111998154675498027144515711618535140372169771248067785220) (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8296660765975626390231609254977417175449355279140982091510412267258749869839111998154675498027144515711618535140372169771248067785220 : Int) * (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 : Int) = (-16593321531951252780463218509954834350898710558281964183020824534517499739678223996309350996054289031423237070280744339542496135570440 : Int) * 1 * 162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) = N3.frac (-16593321531951252780463218509954834350898710558281964183020824534517499739678223996309350996054289031423237070280744339542496135570440) (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1799265600357322474559284149051246331431145260949785910195406548297006363948843392679701446848334503015883418714011961391686978786296287749858909277060135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53292360905 : Int) * (524782717562749937110539684579878420904051490231007540433023945885881457069567676096521261943732481301867295024420499160400390625 : Int) * (1799265600357322474559284149051246331431145260949785910195406548297006363948843392679701446848334503015883418714011961391686978786296287749858909277060135511 : Int) = (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625 : Int) * 1046219266871 * 1719778690119624728326395597726409834448070941130533645201207509905246404458177674579956255832505959783931877758220613635953463993446303646607841 := rfl
  have hBridge32 : ((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) = N3.frac (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625) (1799265600357322474559284149051246331431145260949785910195406548297006363948843392679701446848334503015883418714011961391686978786296287749858909277060135511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1046219266871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53292360905 : Int) * (-53292360905 : Int) * (1094574754372092718130641 : Int) = (2840075730828772419025 : Int) * 1046219266871 * 1046219266871 := rfl
  have hBridge37 : (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) = N3.frac (2840075730828772419025) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082P02LogY ^ 2) = (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogY) := pow_two q11EdgeS002G011082P02LogY
  have hBridge39 : (q11EdgeS002G011082P02LogY ^ 2) = N3.frac (2840075730828772419025) (1094574754372092718130641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1094574754372092718130641 - (2840075730828772419025 : Int) * 1) * (1094574754372092718130641 : Int) = (1091734678641263945711616 : Int) * 1 * 1094574754372092718130641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2)) = N3.frac (1091734678641263945711616) (1094574754372092718130641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1799265600357322474559284149051246331431145260949785910195406548297006363948843392679701446848334503015883418714011961391686978786296287749858909277060135511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1094574754372092718130641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1794597074480511718051839410416297959414551103079065095738609772236558449395569941157482314930146727244560415756914847309487422718339027016409230998016884736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1091734678641263945711616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625 : Int) * 1094574754372092718130641 * (1794597074480511718051839410416297959414551103079065095738609772236558449395569941157482314930146727244560415756914847309487422718339027016409230998016884736 : Int) = (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625 : Int) * 1799265600357322474559284149051246331431145260949785910195406548297006363948843392679701446848334503015883418714011961391686978786296287749858909277060135511 * (1091734678641263945711616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))) = N3.frac (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625) (1794597074480511718051839410416297959414551103079065095738609772236558449395569941157482314930146727244560415756914847309487422718339027016409230998016884736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1794597074480511718051839410416297959414551103079065095738609772236558449395569941157482314930146727244560415756914847309487422718339027016409230998016884736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625 : Int) * (897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368 : Int) = (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625 : Int) * 1 * 1794597074480511718051839410416297959414551103079065095738609772236558449395569941157482314930146727244560415756914847309487422718339027016409230998016884736 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2)))) = N3.frac (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625) (897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G011082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G011082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G011082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((992926905967 : Int) * 549755813888 - (496463452983 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G011082P02LogUp - q11EdgeS002G011082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (992926905966 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (496463452983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (992926905966 : Int) = (1 : Int) * 1099511627776 * (496463452983 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082P02LogUp - q11EdgeS002G011082P02LogDown) / q11EdgeS002G011082P02LogDown) = N3.frac (1) (992926905966) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16593321531951252780463218509954834350898710558281964183020824534517499739678223996309350996054289031423237070280744339542496135570440 : Int) * 897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368 - (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625 : Int) * 162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029) * (9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048 : Int) = (-1006416919459776224525798322322838293833299879114296365688067586560013256635386335943452237478872011755085746154069309572731968188340626582119678050591129155 : Int) * 162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 * 897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) = N3.frac (-1006416919459776224525798322322838293833299879114296365688067586560013256635386335943452237478872011755085746154069309572731968188340626582119678050591129155) (9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1006416919459776224525798322322838293833299879114296365688067586560013256635386335943452237478872011755085746154069309572731968188340626582119678050591129155 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048) * (4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 : Int) = (6044722560467932422963061086540519305744740056947131912889231220522486540917425896191339593213683222064782919308000967793322601278088095899829556950188938916136457388777441 : Int) * 9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) + ((q11EdgeS002G011082P02LogK : Rat) * L2.lo)) = N3.frac (6044722560467932422963061086540519305744740056947131912889231220522486540917425896191339593213683222064782919308000967793322601278088095899829556950188938916136457388777441) (4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3290094636547604816428372252429879592260010355644952675520784582433690490558544892122050910705268999948360762221010553400726941650288216196750256829697622016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16593321531951252780463218509954834350898710558281964183020824534517499739678223996309350996054289031423237070280744339542496135570440 : Int) * 897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368 + (27966909981060751632760933749955744107840208394093935666533092104657584554198664286857952706511433196310276136857528029736307101490478515625 : Int) * 162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029) * (3290094636547604816428372252429879592260010355644952675520784582433690490558544892122050910705268999948360762221010553400726941650288216196750256829697622016 : Int) = (-335472306486591869751259579662100791030919126695975331067827638831142864302453344492197348369419233626708734300846330248885652440907990794454481753354595135 : Int) * 162736527335274031165938673346302140382998700100721489760054873525538382888674178064104260371729074271160699699715596053176780987547029 * 897298537240255859025919705208148979707275551539532547869304886118279224697784970578741157465073363622280207878457423654743711359169513508204615499008442368 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) = N3.frac (-335472306486591869751259579662100791030919126695975331067827638831142864302453344492197348369419233626708734300846330248885652440907990794454481753354595135) (3290094636547604816428372252429879592260010355644952675520784582433690490558544892122050910705268999948360762221010553400726941650288216196750256829697622016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3290094636547604816428372252429879592260010355644952675520784582433690490558544892122050910705268999948360762221010553400726941650288216196750256829697622016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (992926905966 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-335472306486591869751259579662100791030919126695975331067827638831142864302453344492197348369419233626708734300846330248885652440907990794454481753354595135 : Int) * 992926905966 + (1 : Int) * 3290094636547604816428372252429879592260010355644952675520784582433690490558544892122050910705268999948360762221010553400726941650288216196750256829697622016) * (9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048 : Int) = (-1006416919449835014583277590669064451653980568347769117379936453140200723482185227072331328968382026002531960385675129538895101243797167743390907335555858877 : Int) * 3290094636547604816428372252429879592260010355644952675520784582433690490558544892122050910705268999948360762221010553400726941650288216196750256829697622016 * 992926905966 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) + ((q11EdgeS002G011082P02LogUp - q11EdgeS002G011082P02LogDown) / q11EdgeS002G011082P02LogDown)) = N3.frac (-1006416919449835014583277590669064451653980568347769117379936453140200723482185227072331328968382026002531960385675129538895101243797167743390907335555858877) (9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1006416919449835014583277590669064451653980568347769117379936453140200723482185227072331328968382026002531960385675129538895101243797167743390907335555858877 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048) * (4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 : Int) = (6044722560472672761270566360108224207953969308942746215458473314349582645160859760959235793133308149158902034771556205579390102116305603338075870219297234154240563119300639 : Int) * 9870283909642814449285116757289638776780031066934858026562353747301071471675634676366152732115806999845082286663031660202180824950864648590250770489092866048 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) + ((q11EdgeS002G011082P02LogUp - q11EdgeS002G011082P02LogDown) / q11EdgeS002G011082P02LogDown)) + ((q11EdgeS002G011082P02LogK : Rat) * L2.hi)) = N3.frac (6044722560472672761270566360108224207953969308942746215458473314349582645160859760959235793133308149158902034771556205579390102116305603338075870219297234154240563119300639) (4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1412135799363 : Int) * 4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 ≤ (6044722560467932422963061086540519305744740056947131912889231220522486540917425896191339593213683222064782919308000967793322601278088095899829556950188938916136457388777441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3847957951274845322285651500467912430127292790232839035585121605494220754211273354360049520736930726370851564363143743750429611094752106145999579698117416472746628497801216 rfl
  have hInt115 : (6044722560467932422963061086540519305744740056947131912889231220522486540917425896191339593213683222064782919308000967793322601278088095899829556950188938916136457388777441 : Int) * 1099511627776 < ((1412135799363 : Int)+1) * 4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 858560178857264533978995390787294048363551491409530247405502701804950441617943925248749809075980784022807210328929916242828304855481662598588685954106583527253371502198783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) + ((q11EdgeS002G011082P02LogK : Rat) * L2.lo))) = N3.frac (1412135799363) 1099511627776 := root129_rdn_cert (1412135799363 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1412135799365 : Int)-1) * 4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 < (6044722560472672761270566360108224207953969308942746215458473314349582645160859760959235793133308149158902034771556205579390102116305603338075870219297234154240563119300639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4353496909836787644152408581697259343689226739564823287043456370081199169134263275382774147564253416148105091920890384197947728912110038749500947318128208389117669606948863 rfl
  have hInt119 : (6044722560472672761270566360108224207953969308942746215458473314349582645160859760959235793133308149158902034771556205579390102116305603338075870219297234154240563119300639 : Int) * 1099511627776 ≤ (1412135799365 : Int) * 4706518130132109856264646891255206478490844281642369282990624307299171195829217279608799329812911510393658774692073659993257915950233768744588265652224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 353021220295322212112238309557947134801617542077545995947167937217972026694954004226025182248658094245553682771183275795310187038123729995087318334095791610882330393051136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) + ((q11EdgeS002G011082P02LogUp - q11EdgeS002G011082P02LogDown) / q11EdgeS002G011082P02LogDown)) + ((q11EdgeS002G011082P02LogK : Rat) * L2.hi))) = N3.frac (1412135799365) 1099511627776 := root129_rup_cert (1412135799365 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082P02LogPositive.lo = N3.frac (1412135799363) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G011082P02LogPositive.hi = N3.frac (1412135799365) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1412135799363 : Int) * 1099511627776 = (1412135799363 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) + ((q11EdgeS002G011082P02LogK : Rat) * L2.lo))) = q11EdgeS002G011082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1412135799365 : Int) * 1099511627776 = (1412135799365 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082P02LogY * q11EdgeS002G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082P02LogY) * q11EdgeS002G011082P02LogP6) / ((1 : Rat) - (q11EdgeS002G011082P02LogY ^ 2))))) + ((q11EdgeS002G011082P02LogUp - q11EdgeS002G011082P02LogDown) / q11EdgeS002G011082P02LogDown)) + ((q11EdgeS002G011082P02LogK : Rat) * L2.hi))) = q11EdgeS002G011082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082P02LogValue : QI := ⟨((1412135799363 : Rat) / 1099511627776), ((1412135799365 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082P02LogValue_exact : logI q11EdgeS002G011082P02LogArgument = q11EdgeS002G011082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P02LogArgument q11EdgeS002G011082P02LogK q11EdgeS002G011082P02LogPositive q11EdgeS002G011082P02LogValue q11EdgeS002G011082P02LogK_exact q11EdgeS002G011082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P02LogArgument = N3.frac (22265834526853209802222993834800575913721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (22265834526853209802222993834800575913721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22265834526853209802222993834800575913720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P02LogPositive.lo = N3.frac (1412135799363) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G011082P02LogPositive.hi = N3.frac (1412135799365) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G011082P02LogValue.lo = N3.frac (1412135799363) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G011082P02LogValue.hi = N3.frac (1412135799365) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1412135799363 : Int) * 1099511627776 = (1412135799363 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G011082P02LogPositive.lo = q11EdgeS002G011082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1412135799365 : Int) * 1099511627776 = (1412135799365 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G011082P02LogPositive.hi = q11EdgeS002G011082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P02AtanMagnitude : Rat := ((148686492523906155061 : Rat) / 12576226293750000000)
def q11EdgeS002G011082P02AtanReduced : Rat := ((12576226293750000000 : Rat) / 148686492523906155061)
def q11EdgeS002G011082P02AtanRatio : Rat := ((12576226293750000000 : Rat) / 148686492523906155061)
def q11EdgeS002G011082P02AtanDown : Rat := ((23249770051 : Rat) / 274877906944)
def q11EdgeS002G011082P02AtanUp : Rat := ((92999080205 : Rat) / 1099511627776)
def q11EdgeS002G011082P02AtanIndex : Nat := 0
theorem q11EdgeS002G011082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P02AtanArgument = q11EdgeS002G011082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P02AtanArgument = N3.frac (148686492523906155061) (12576226293750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (0 : Int) * 12576226293750000000 ≤ (148686492523906155061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148686492523906155061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P02AtanMagnitude = N3.frac (148686492523906155061) (12576226293750000000) := rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148686492523906155061 : Int) * 12576226293750000000 = (148686492523906155061 : Int) * 12576226293750000000 := rfl
  have hBridge11 : q11EdgeS002G011082P02AtanArgument = q11EdgeS002G011082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P02AtanMagnitude = q11EdgeS002G011082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P02AtanMagnitude = N3.frac (148686492523906155061) (12576226293750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (1 : Int) * 12576226293750000000 < (148686492523906155061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136110266230156155060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12576226293750000000 * (148686492523906155061 : Int) = (12576226293750000000 : Int) * 1 * (148686492523906155061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P02AtanMagnitude) = N3.frac (12576226293750000000) (148686492523906155061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P02AtanReduced = N3.frac (12576226293750000000) (148686492523906155061) := rfl
  have hInt14 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12576226293750000000 : Int) * 148686492523906155061 = (12576226293750000000 : Int) * 148686492523906155061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P02AtanMagnitude) = q11EdgeS002G011082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P02AtanIndex_exact : atIdx q11EdgeS002G011082P02AtanReduced = q11EdgeS002G011082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P02AtanReduced = N3.frac (12576226293750000000) (148686492523906155061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148686492523906155061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148686492523906155060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12576226293750000000 : Int) * 8 < (1 : Int) * 148686492523906155061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48076682173906155060 rfl
  have hBridge13 : q11EdgeS002G011082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082P02AtanIndex]
theorem q11EdgeS002G011082P02AtanRatio_exact : (q11EdgeS002G011082P02AtanReduced - (q11EdgeS002G011082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P02AtanReduced * ((q11EdgeS002G011082P02AtanIndex : Rat) / 4)) = q11EdgeS002G011082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P02AtanReduced = N3.frac (12576226293750000000) (148686492523906155061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12576226293750000000 : Int) * 1 - (0 : Int) * 148686492523906155061) * (148686492523906155061 : Int) = (12576226293750000000 : Int) * 148686492523906155061 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082P02AtanReduced - ((q11EdgeS002G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12576226293750000000) (148686492523906155061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12576226293750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148686492523906155061 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082P02AtanReduced * ((q11EdgeS002G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P02AtanReduced * ((q11EdgeS002G011082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12576226293750000000 : Int) * 1 * (148686492523906155061 : Int) = (12576226293750000000 : Int) * 148686492523906155061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P02AtanReduced - ((q11EdgeS002G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P02AtanReduced * ((q11EdgeS002G011082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12576226293750000000) (148686492523906155061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P02AtanRatio = N3.frac (12576226293750000000) (148686492523906155061) := rfl
  have hInt35 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148686492523906155061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12576226293750000000 : Int) * 148686492523906155061 = (12576226293750000000 : Int) * 148686492523906155061 := rfl
  have hBridge38 : ((q11EdgeS002G011082P02AtanReduced - ((q11EdgeS002G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P02AtanReduced * ((q11EdgeS002G011082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P02AtanDown_exact : rdn q11EdgeS002G011082P02AtanRatio = q11EdgeS002G011082P02AtanDown := by
  have hBridge1 : q11EdgeS002G011082P02AtanRatio = N3.frac (12576226293750000000) (148686492523906155061) := rfl
  have hInt2 : 0 < (148686492523906155061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92999080204 : Int) * 148686492523906155061 ≤ (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38199133312800487556 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 < ((92999080204 : Int)+1) * 148686492523906155061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110487359211105667504 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P02AtanRatio) = N3.frac (92999080204) 1099511627776 := root129_rdn_cert (92999080204 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92999080204 : Int) * 274877906944 = (23249770051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P02AtanRatio) = q11EdgeS002G011082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P02AtanUp_exact : rup q11EdgeS002G011082P02AtanRatio = q11EdgeS002G011082P02AtanUp := by
  have hBridge1 : q11EdgeS002G011082P02AtanRatio = N3.frac (12576226293750000000) (148686492523906155061) := rfl
  have hInt2 : 0 < (148686492523906155061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92999080205 : Int)-1) * 148686492523906155061 < (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38199133312800487555 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 ≤ (92999080205 : Int) * 148686492523906155061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110487359211105667505 rfl
  have hBridge5 : (rup q11EdgeS002G011082P02AtanRatio) = N3.frac (92999080205) 1099511627776 := root129_rup_cert (92999080205 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P02AtanUp = N3.frac (92999080205) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92999080205 : Int) * 1099511627776 = (92999080205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P02AtanRatio) = q11EdgeS002G011082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P02AtanH0 : Rat := ((8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G011082P02AtanH1 : Rat := ((37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G011082P02AtanH2 : Rat := ((297412766202621711575573645121354200472161866055499158962616670191921533 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G011082P02AtanH3 : Rat := ((562063588310953312953275223172929286972180730095 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G011082P02AtanH4 : Rat := ((826271534718238168727087 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G011082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P02AtanP1 : Rat := ((540551807424376542601 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G011082P02AtanP2 : Rat := ((292196256509760263082861509923978367845201 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G011082P02AtanP3 : Rat := ((157947214578987660444803179778635884526870486921468390749907801 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G011082P02AtanP4 : Rat := ((85378652318317616920629827750894826608431714959954375635482890782499569247898730401 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G011082P02AtanP5 : Rat := ((46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G011082P02AtanP6 : Rat := ((24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G011082P02AtanH6_exact : hsum (-q11EdgeS002G011082P02AtanDown ^ 2) 6 0 = q11EdgeS002G011082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge8 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (-540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P02AtanH5_exact : hsum (-q11EdgeS002G011082P02AtanDown ^ 2) 5 1 = q11EdgeS002G011082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge8 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (-540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-540551807424376542601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH6)) = q11EdgeS002G011082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P02AtanDown ^ 2) 5 0 q11EdgeS002G011082P02AtanH6 q11EdgeS002G011082P02AtanH5 q11EdgeS002G011082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0bb1897fa8e97642 : q11EdgeS002G011082P02AtanH4 = N3.frac (826271534718238168727087) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanH4_exact : hsum (-q11EdgeS002G011082P02AtanDown ^ 2) 4 2 = q11EdgeS002G011082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge8 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (-540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P02AtanH4 = N3.frac (826271534718238168727087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0bb1897fa8e97642
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-540551807424376542601 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-540551807424376542601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH5) = N3.frac (-540551807424376542601) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-540551807424376542601 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826271534718238168727087 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH5)) = N3.frac (826271534718238168727087) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826271534718238168727087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826271534718238168727087 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH5)) = q11EdgeS002G011082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P02AtanDown ^ 2) 4 1 q11EdgeS002G011082P02AtanH5 q11EdgeS002G011082P02AtanH4 q11EdgeS002G011082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13cc2d7b5735b623 : q11EdgeS002G011082P02AtanH3 = N3.frac (562063588310953312953275223172929286972180730095) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanH3_exact : hsum (-q11EdgeS002G011082P02AtanDown ^ 2) 3 3 = q11EdgeS002G011082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge8 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (-540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P02AtanH3 = N3.frac (562063588310953312953275223172929286972180730095) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_13cc2d7b5735b623
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P02AtanH4 = N3.frac (826271534718238168727087) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0bb1897fa8e97642
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-540551807424376542601 : Int) * (826271534718238168727087 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-446642571515257135115145818438683862198133287 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH4) = N3.frac (-446642571515257135115145818438683862198133287) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-446642571515257135115145818438683862198133287 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562063588310953312953275223172929286972180730095 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH4)) = N3.frac (562063588310953312953275223172929286972180730095) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562063588310953312953275223172929286972180730095 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562063588310953312953275223172929286972180730095 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH4)) = q11EdgeS002G011082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P02AtanDown ^ 2) 3 2 q11EdgeS002G011082P02AtanH4 q11EdgeS002G011082P02AtanH3 q11EdgeS002G011082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a0d34ba06864a847 : q11EdgeS002G011082P02AtanH2 = N3.frac (297412766202621711575573645121354200472161866055499158962616670191921533) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanH2_exact : hsum (-q11EdgeS002G011082P02AtanDown ^ 2) 2 4 = q11EdgeS002G011082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge8 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (-540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P02AtanH2 = N3.frac (297412766202621711575573645121354200472161866055499158962616670191921533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a0d34ba06864a847
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P02AtanH3 = N3.frac (562063588310953312953275223172929286972180730095) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_13cc2d7b5735b623
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-540551807424376542601 : Int) * (562063588310953312953275223172929286972180730095 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-303824488548916493538843632703892887425358260326141741572032050277095 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH3) = N3.frac (-303824488548916493538843632703892887425358260326141741572032050277095) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-303824488548916493538843632703892887425358260326141741572032050277095 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297412766202621711575573645121354200472161866055499158962616670191921533 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH3)) = N3.frac (297412766202621711575573645121354200472161866055499158962616670191921533) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297412766202621711575573645121354200472161866055499158962616670191921533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297412766202621711575573645121354200472161866055499158962616670191921533 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH3)) = q11EdgeS002G011082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P02AtanDown ^ 2) 2 3 q11EdgeS002G011082P02AtanH3 q11EdgeS002G011082P02AtanH2 q11EdgeS002G011082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_86bc438834cfdd4a : q11EdgeS002G011082P02AtanH1 = N3.frac (37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanH1_exact : hsum (-q11EdgeS002G011082P02AtanDown ^ 2) 1 5 = q11EdgeS002G011082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge8 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (-540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P02AtanH1 = N3.frac (37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_86bc438834cfdd4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P02AtanH2 = N3.frac (297412766202621711575573645121354200472161866055499158962616670191921533) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a0d34ba06864a847
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-540551807424376542601 : Int) * (297412766202621711575573645121354200472161866055499158962616670191921533 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-160767008321910695776077296712263711192122576564276727128891881184384785769494886295223727333 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH2) = N3.frac (-160767008321910695776077296712263711192122576564276727128891881184384785769494886295223727333) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-160767008321910695776077296712263711192122576564276727128891881184384785769494886295223727333 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH2)) = N3.frac (37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH2)) = q11EdgeS002G011082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P02AtanDown ^ 2) 1 4 q11EdgeS002G011082P02AtanH2 q11EdgeS002G011082P02AtanH1 q11EdgeS002G011082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ab84893124552e7d : q11EdgeS002G011082P02AtanH0 = N3.frac (8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanH0_exact : hsum (-q11EdgeS002G011082P02AtanDown ^ 2) 0 6 = q11EdgeS002G011082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge8 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (-540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P02AtanH0 = N3.frac (8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ab84893124552e7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P02AtanH1 = N3.frac (37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_86bc438834cfdd4a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-540551807424376542601 : Int) * (37483657834339392178464799025093044705039013338382225184626983622884581633856967443973959781147 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-20261858991229050209126652064422596636691922419816400603593996232794695360351604107626858749072620606427590482143347 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH1) = N3.frac (-20261858991229050209126652064422596636691922419816400603593996232794695360351604107626858749072620606427590482143347) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-20261858991229050209126652064422596636691922419816400603593996232794695360351604107626858749072620606427590482143347 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH1)) = N3.frac (8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P02AtanDown ^ 2)) * q11EdgeS002G011082P02AtanH1)) = q11EdgeS002G011082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P02AtanDown ^ 2) 0 5 q11EdgeS002G011082P02AtanH1 q11EdgeS002G011082P02AtanH0 q11EdgeS002G011082P02AtanH1_exact hBridge33
theorem q11EdgeS002G011082P02AtanP0_exact : (q11EdgeS002G011082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b93fa292331ebe20 : q11EdgeS002G011082P02AtanP1 = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanP1_exact : (q11EdgeS002G011082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P02AtanP1 = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b93fa292331ebe20
  have hBridge2 : q11EdgeS002G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge10 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (540551807424376542601 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P02AtanP0 * (q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (540551807424376542601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (540551807424376542601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P02AtanP0 * (q11EdgeS002G011082P02AtanDown ^ 2)) = q11EdgeS002G011082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02AtanDown ^ 2) 0 q11EdgeS002G011082P02AtanP0 q11EdgeS002G011082P02AtanP1 q11EdgeS002G011082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_96174ddbc9e24c49 : q11EdgeS002G011082P02AtanP2 = N3.frac (292196256509760263082861509923978367845201) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanP2_exact : (q11EdgeS002G011082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P02AtanP2 = N3.frac (292196256509760263082861509923978367845201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_96174ddbc9e24c49
  have hBridge2 : q11EdgeS002G011082P02AtanP1 = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b93fa292331ebe20
  have hBridge3 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge10 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (540551807424376542601 : Int) * (540551807424376542601 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (292196256509760263082861509923978367845201 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P02AtanP1 * (q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (292196256509760263082861509923978367845201) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292196256509760263082861509923978367845201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (292196256509760263082861509923978367845201 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P02AtanP1 * (q11EdgeS002G011082P02AtanDown ^ 2)) = q11EdgeS002G011082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02AtanDown ^ 2) 1 q11EdgeS002G011082P02AtanP1 q11EdgeS002G011082P02AtanP2 q11EdgeS002G011082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_235c0ade84167951 : q11EdgeS002G011082P02AtanP3 = N3.frac (157947214578987660444803179778635884526870486921468390749907801) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanP3_exact : (q11EdgeS002G011082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P02AtanP3 = N3.frac (157947214578987660444803179778635884526870486921468390749907801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_235c0ade84167951
  have hBridge2 : q11EdgeS002G011082P02AtanP2 = N3.frac (292196256509760263082861509923978367845201) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_96174ddbc9e24c49
  have hBridge3 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge10 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292196256509760263082861509923978367845201 : Int) * (540551807424376542601 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (157947214578987660444803179778635884526870486921468390749907801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P02AtanP2 * (q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (157947214578987660444803179778635884526870486921468390749907801) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157947214578987660444803179778635884526870486921468390749907801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (157947214578987660444803179778635884526870486921468390749907801 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P02AtanP2 * (q11EdgeS002G011082P02AtanDown ^ 2)) = q11EdgeS002G011082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02AtanDown ^ 2) 2 q11EdgeS002G011082P02AtanP2 q11EdgeS002G011082P02AtanP3 q11EdgeS002G011082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b441e027b144b7d8 : q11EdgeS002G011082P02AtanP4 = N3.frac (85378652318317616920629827750894826608431714959954375635482890782499569247898730401) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanP4_exact : (q11EdgeS002G011082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P02AtanP4 = N3.frac (85378652318317616920629827750894826608431714959954375635482890782499569247898730401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b441e027b144b7d8
  have hBridge2 : q11EdgeS002G011082P02AtanP3 = N3.frac (157947214578987660444803179778635884526870486921468390749907801) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_235c0ade84167951
  have hBridge3 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge10 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157947214578987660444803179778635884526870486921468390749907801 : Int) * (540551807424376542601 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (85378652318317616920629827750894826608431714959954375635482890782499569247898730401 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P02AtanP3 * (q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (85378652318317616920629827750894826608431714959954375635482890782499569247898730401) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85378652318317616920629827750894826608431714959954375635482890782499569247898730401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (85378652318317616920629827750894826608431714959954375635482890782499569247898730401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P02AtanP3 * (q11EdgeS002G011082P02AtanDown ^ 2)) = q11EdgeS002G011082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02AtanDown ^ 2) 3 q11EdgeS002G011082P02AtanP3 q11EdgeS002G011082P02AtanP4 q11EdgeS002G011082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_948e8ea1069d4365 : q11EdgeS002G011082P02AtanP5 = N3.frac (46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanP5_exact : (q11EdgeS002G011082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P02AtanP5 = N3.frac (46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_948e8ea1069d4365
  have hBridge2 : q11EdgeS002G011082P02AtanP4 = N3.frac (85378652318317616920629827750894826608431714959954375635482890782499569247898730401) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b441e027b144b7d8
  have hBridge3 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge10 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (85378652318317616920629827750894826608431714959954375635482890782499569247898730401 : Int) * (540551807424376542601 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P02AtanP4 * (q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P02AtanP4 * (q11EdgeS002G011082P02AtanDown ^ 2)) = q11EdgeS002G011082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02AtanDown ^ 2) 4 q11EdgeS002G011082P02AtanP4 q11EdgeS002G011082P02AtanP5 q11EdgeS002G011082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2b6df801bac98677 : q11EdgeS002G011082P02AtanP6 = N3.frac (24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanP6_exact : (q11EdgeS002G011082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P02AtanP6 = N3.frac (24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2b6df801bac98677
  have hBridge2 : q11EdgeS002G011082P02AtanP5 = N3.frac (46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_948e8ea1069d4365
  have hBridge3 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23249770051 : Int) * (23249770051 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (540551807424376542601 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P02AtanDown ^ 2) = (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanDown) := pow_two q11EdgeS002G011082P02AtanDown
  have hBridge10 : (q11EdgeS002G011082P02AtanDown ^ 2) = N3.frac (540551807424376542601) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46151584826124024309160712538611406922418355357775900416819617030951647581039348345461429698753790313001 : Int) * (540551807424376542601 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P02AtanP5 * (q11EdgeS002G011082P02AtanDown ^ 2)) = N3.frac (24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P02AtanP5 * (q11EdgeS002G011082P02AtanDown ^ 2)) = q11EdgeS002G011082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P02AtanDown ^ 2) 5 q11EdgeS002G011082P02AtanP5 q11EdgeS002G011082P02AtanP6 q11EdgeS002G011082P02AtanP5_exact hBridge19
def q11EdgeS002G011082P02AtanSeries : QI := ⟨((194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Rat) / (45045 * 2 ^ 494)), ((194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G011082P02AtanShifted : QI := ⟨((194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Rat) / (45045 * 2 ^ 494)), ((194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G011082P02AtanPositive : QI := ⟨((65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313 : Rat) / (859165191650390625 * 2 ^ 494)), ((65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G011082P02AtanValue : QI := ⟨((817165287549 : Rat) / 549755813888), ((408582643775 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_8863f9f6844f8460 : q11EdgeS002G011082P02AtanSeries.lo = N3.frac (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c051c21a69c65a74 : q11EdgeS002G011082P02AtanSeries.hi = N3.frac (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanSeries_exact : atser q11EdgeS002G011082P02AtanRatio = q11EdgeS002G011082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P02AtanRatio q11EdgeS002G011082P02AtanDown q11EdgeS002G011082P02AtanUp q11EdgeS002G011082P02AtanH0 q11EdgeS002G011082P02AtanP6 q11EdgeS002G011082P02AtanSeries
    q11EdgeS002G011082P02AtanDown_exact q11EdgeS002G011082P02AtanUp_exact q11EdgeS002G011082P02AtanH0_exact q11EdgeS002G011082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P02AtanDown = N3.frac (23249770051) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G011082P02AtanUp = N3.frac (92999080205) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082P02AtanH0 = N3.frac (8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ab84893124552e7d
  have hBridge7 : q11EdgeS002G011082P02AtanP6 = N3.frac (24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_2b6df801bac98677
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23249770051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23249770051 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23249770051 : Int) * (8512735107915450354200052969622928768025889113340356893423958294124169425779513068926775177074441922855757783668676493 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (197919133764108890685257733595752782033754643099987574270379744392601163590738390279296836223955581615550649711650131633759111143 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanH0) = N3.frac (197919133764108890685257733595752782033754643099987574270379744392601163590738390279296836223955581615550649711650131633759111143) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23249770051 : Int) * (24947322593260772150496036996100054001923089385810113955797438178978471893426155691487719685449818287347340634182490000655601 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (580019513681429954777737625746115039333394140007603971822396415996137653601524698376014380777054325680560312511111402885849562495205651 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanP6) = N3.frac (580019513681429954777737625746115039333394140007603971822396415996137653601524698376014380777054325680560312511111402885849562495205651) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (580019513681429954777737625746115039333394140007603971822396415996137653601524698376014380777054325680560312511111402885849562495205651 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (580019513681429954777737625746115039333394140007603971822396415996137653601524698376014380777054325680560312511111402885849562495205651 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanP6) / (13 : Rat)) = N3.frac (580019513681429954777737625746115039333394140007603971822396415996137653601524698376014380777054325680560312511111402885849562495205651) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((197919133764108890685257733595752782033754643099987574270379744392601163590738390279296836223955581615550649711650131633759111143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (580019513681429954777737625746115039333394140007603971822396415996137653601524698376014380777054325680560312511111402885849562495205651 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanH0) - ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanP6) / (13 : Rat))) = N3.frac (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((197919133764108890685257733595752782033754643099987574270379744392601163590738390279296836223955581615550649711650131633759111143 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (580019513681429954777737625746115039333394140007603971822396415996137653601524698376014380777054325680560312511111402885849562495205651 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194406510190096133215807300248636754998060525734384162189143472128314864152320275812662132805892330400692988134536591667939972491893518663432225849002539 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanH0) + ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanP6) / (13 : Rat))) = N3.frac (194406510190096133215807300248636754998060525734384162189143472128314864152320275812662132805892330400692988134536591667939972491893518663432225849002539) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((92999080205 : Int) * 274877906944 - (23249770051 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G011082P02AtanUp - q11EdgeS002G011082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((194406510190096133215807300248636754998060525734384162189143472128314864152320275812662132805892330400692988134536591667939972491893518663432225849002539 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanH0) + ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P02AtanUp - q11EdgeS002G011082P02AtanDown)) = N3.frac (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082P02AtanSeries.lo = N3.frac (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8863f9f6844f8460
  have hBridge52 : q11EdgeS002G011082P02AtanSeries.hi = N3.frac (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c051c21a69c65a74
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanH0) - ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanP6) / (13 : Rat))) = q11EdgeS002G011082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanH0) + ((q11EdgeS002G011082P02AtanDown * q11EdgeS002G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P02AtanUp - q11EdgeS002G011082P02AtanDown)) = q11EdgeS002G011082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e780f101d3e3bf1c : q11EdgeS002G011082P02AtanShifted.lo = N3.frac (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34c29f47648c1211 : q11EdgeS002G011082P02AtanShifted.hi = N3.frac (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanShifted_exact : atanS q11EdgeS002G011082P02AtanReduced = q11EdgeS002G011082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P02AtanReduced q11EdgeS002G011082P02AtanRatio q11EdgeS002G011082P02AtanIndex q11EdgeS002G011082P02AtanSeries q11EdgeS002G011082P02AtanShifted
    q11EdgeS002G011082P02AtanIndex_exact q11EdgeS002G011082P02AtanRatio_exact q11EdgeS002G011082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P02AtanSeries.lo = N3.frac (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8863f9f6844f8460
  have hBridge5 : q11EdgeS002G011082P02AtanSeries.hi = N3.frac (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c051c21a69c65a74
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082P02AtanSeries.lo) = N3.frac (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082P02AtanSeries.hi) = N3.frac (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082P02AtanShifted.lo = N3.frac (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e780f101d3e3bf1c
  have hBridge17 : q11EdgeS002G011082P02AtanShifted.hi = N3.frac (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34c29f47648c1211
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082P02AtanSeries.lo) = q11EdgeS002G011082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082P02AtanSeries.hi) = q11EdgeS002G011082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2f1fe7bb7c6e3a7f : q11EdgeS002G011082P02AtanPositive.lo = N3.frac (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d0aa9cc8a64392cf : q11EdgeS002G011082P02AtanPositive.hi = N3.frac (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P02AtanPositive_exact : atanP q11EdgeS002G011082P02AtanMagnitude = q11EdgeS002G011082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P02AtanMagnitude q11EdgeS002G011082P02AtanReduced q11EdgeS002G011082P02AtanShifted q11EdgeS002G011082P02AtanPositive
    q11EdgeS002G011082P02AtanReduced_exact q11EdgeS002G011082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P02AtanMagnitude = N3.frac (148686492523906155061) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (1 : Int) * 12576226293750000000 < (148686492523906155061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136110266230156155060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P02AtanShifted.lo = N3.frac (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e780f101d3e3bf1c
  have hBridge24 : q11EdgeS002G011082P02AtanShifted.hi = N3.frac (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_34c29f47648c1211
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (194406510192191522037304619441263589617344696246381587795041727617939166617734157203578485411090940056974682842420402726228245130934546895775326468491819 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P02AtanShifted.hi) = N3.frac (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (194406510190092113680577487939050145276314105157161581767753219432790134945157422578722674239732584621034203148059625384974270489871519725964134073841109 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P02AtanShifted.lo) = N3.frac (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P02AtanPositive.lo = N3.frac (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2f1fe7bb7c6e3a7f
  have hBridge46 : q11EdgeS002G011082P02AtanPositive.hi = N3.frac (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0aa9cc8a64392cf
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P02AtanShifted.hi) = q11EdgeS002G011082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P02AtanShifted.lo) = q11EdgeS002G011082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P02AtanValue_exact : atanI q11EdgeS002G011082P02AtanArgument = q11EdgeS002G011082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P02AtanArgument q11EdgeS002G011082P02AtanMagnitude q11EdgeS002G011082P02AtanPositive q11EdgeS002G011082P02AtanValue
    q11EdgeS002G011082P02AtanMagnitude_exact q11EdgeS002G011082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P02AtanArgument = N3.frac (148686492523906155061) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (0 : Int) * 12576226293750000000 ≤ (148686492523906155061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148686492523906155061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P02AtanPositive.lo = N3.frac (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2f1fe7bb7c6e3a7f
  have hBridge10 : q11EdgeS002G011082P02AtanPositive.hi = N3.frac (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d0aa9cc8a64392cf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1634330575098 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13148759678183046290774851683268307133450244950378480511258156386332590467384446416600189097875179065825488114616507607958809669839638122302297025691384978296052645888 rfl
  have hInt13 : (65318260530324194398326334546331499467427810305223120439051137178891320490334043045358966711368874714142199921030886521823312183087322101813977010787329979370489477313 : Int) * 1099511627776 < ((1634330575098 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30794728899624413103782663071742060442314006092228902454507695253143931399845660570374557281029507134454013170497167807142894725308343381329528279908615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P02AtanPositive.lo) = N3.frac (1634330575098) 1099511627776 := root129_rdn_cert (1634330575098 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1634330575100 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13233055683227643019222343735192583614758070234095806075942669328755640412989224819855790338921152689798182017276380478207306491213411607441382796586226466087675887615 rfl
  have hInt17 : (65318260530364237435135238304799253888214810508110797513961675890638724616935347252913492935881385483069468666627054418104364662372521581829304723640044183458472822591 : Int) * 1099511627776 ≤ (1634330575100 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30710432894579816375335171019817783961006180808511576889823182310720881454240882167118956039983533510481319267837294936894397903934569896190442509013773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G011082P02AtanPositive.hi) = N3.frac (1634330575100) 1099511627776 := root129_rup_cert (1634330575100 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P02AtanValue.lo = N3.frac (817165287549) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G011082P02AtanValue.hi = N3.frac (408582643775) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634330575098 : Int) * 549755813888 = (817165287549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P02AtanPositive.lo) = q11EdgeS002G011082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634330575100 : Int) * 274877906944 = (408582643775 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P02AtanPositive.hi) = q11EdgeS002G011082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P02 : EV := ⟨⟨((-241660622583 : Rat) / 549755813888), ((-483321245163 : Rat) / 1099511627776)⟩, ⟨((1412135799363 : Rat) / 2199023255552), ((1412135799365 : Rat) / 2199023255552)⟩, ⟨((817165287549 : Rat) / 549755813888), ((408582643775 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G011082P02AtU_exact : edge q11EdgeS002G011082P02U q11EdgeS002G011082Y = q11EdgeS002G011082P02 := by
  refine q11Edge082_exact q11EdgeS002G011082P02U q11EdgeS002G011082Y q11EdgeS002G011082P02LogArgument q11EdgeS002G011082P02AtanArgument q11EdgeS002G011082P02LogValue q11EdgeS002G011082P02AtanValue q11EdgeS002G011082P02
    q11EdgeS002G011082P02LogArgument_exact q11EdgeS002G011082P02AtanArgument_exact q11EdgeS002G011082P02LogValue_exact q11EdgeS002G011082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P02U = N3.frac (148686492523906155061) (78511046564278445000) := rfl
  have hBridge5 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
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
  have hInt17 : 0 < (78511046564278445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78511046564278444999 rfl
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (148686492523906155061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148686492523906155061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P02LogValue.lo = N3.frac (1412135799363) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G011082P02LogValue.hi = N3.frac (1412135799365) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1412135799363 : Int) * (2199023255552 : Int) = (1412135799363 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.lo) = N3.frac (1412135799363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1412135799365 : Int) * (2199023255552 : Int) = (1412135799365 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.hi) = N3.frac (1412135799365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P02AtanValue.lo = N3.frac (817165287549) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G011082P02AtanValue.hi = N3.frac (408582643775) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1412135799363 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786887456189 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.lo) - (1 : Rat)) = N3.frac (-786887456189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148686492523906155061 : Int) * (-786887456189 : Int) * (172647617212574250553720176640000 : Int) = (-116999535871801280625710078122529 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.lo) - (1 : Rat))) = N3.frac (-116999535871801280625710078122529) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (41501831060714964075413504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (817165287549 : Int) * (41501831060714964075413504 : Int) = (9881591899628378164921875 : Int) * 15702209312855689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P02AtanValue.lo) = N3.frac (9881591899628378164921875) (41501831060714964075413504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (41501831060714964075413504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116999535871801280625710078122529 : Int) * 41501831060714964075413504 + (9881591899628378164921875 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (-75892113569347227459635078122529 : Int) * 172647617212574250553720176640000 * 41501831060714964075413504 := rfl
  have hBridge57 : ((q11EdgeS002G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P02AtanValue.lo)) = N3.frac (-75892113569347227459635078122529) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1412135799365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-786887456187 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.hi) - (1 : Rat)) = N3.frac (-786887456187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148686492523906155061 : Int) * (-786887456187 : Int) * (172647617212574250553720176640000 : Int) = (-116999535871503907640662265812407 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.hi) - (1 : Rat))) = N3.frac (-116999535871503907640662265812407) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269761901894647266490187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (408582643775 : Int) * (269761901894647266490187776 : Int) = (64230347347663059486328125 : Int) * 15702209312855689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P02AtanValue.hi) = N3.frac (64230347347663059486328125) (269761901894647266490187776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269761901894647266490187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-116999535871503907640662265812407 : Int) * 269761901894647266490187776 + (64230347347663059486328125 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (-75892113568999549569412265812407 : Int) * 172647617212574250553720176640000 * 269761901894647266490187776 := rfl
  have hBridge77 : ((q11EdgeS002G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P02AtanValue.hi)) = N3.frac (-75892113568999549569412265812407) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-483321245166 : Int) * 172647617212574250553720176640000 ≤ (-75892113569347227459635078122529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130293367957410665731479354474496 rfl
  have hInt80 : (-75892113569347227459635078122529 : Int) * 1099511627776 < ((-483321245166 : Int)+1) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42354249255163584822240822165503 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P02AtanValue.lo))) = N3.frac (-483321245166) 1099511627776 := root129_rdn_cert (-483321245166 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-483321245163 : Int)-1) * 172647617212574250553720176640000 < (-75892113568999549569412265812407 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167274016552871963054810142343167 rfl
  have hInt84 : (-75892113568999549569412265812407 : Int) * 1099511627776 ≤ (-483321245163 : Int) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5373600659702287498910034296832 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P02AtanValue.hi))) = N3.frac (-483321245163) 1099511627776 := root129_rup_cert (-483321245163 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P02.g.lo = N3.frac (-241660622583) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-483321245166 : Int) * 549755813888 = (-241660622583 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P02AtanValue.lo))) = q11EdgeS002G011082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P02.g.hi = N3.frac (-483321245163) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-483321245163 : Int) * 1099511627776 = (-483321245163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P02AtanValue.hi))) = q11EdgeS002G011082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P02.l.lo = N3.frac (1412135799363) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1412135799363 : Int) * 2199023255552 = (1412135799363 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.lo) = q11EdgeS002G011082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P02.l.hi = N3.frac (1412135799365) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1412135799365 : Int) * 2199023255552 = (1412135799365 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P02LogValue.hi) = q11EdgeS002G011082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P02.a.lo = N3.frac (817165287549) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (817165287549 : Int) * 549755813888 = (817165287549 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G011082P02AtanValue.lo = q11EdgeS002G011082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P02.a.hi = N3.frac (408582643775) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (408582643775 : Int) * 274877906944 = (408582643775 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G011082P02AtanValue.hi = q11EdgeS002G011082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P02_exact : edge (q11EdgeS002G011082X - pinnedEdge 2) q11EdgeS002G011082Y = q11EdgeS002G011082P02 := by
  rw [q11EdgeS002G011082P02U_exact]
  exact q11EdgeS002G011082P02AtU_exact

end Li2Lean.P0.Q11Data
end
