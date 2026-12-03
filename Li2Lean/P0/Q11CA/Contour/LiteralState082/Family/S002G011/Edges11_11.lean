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
def q11EdgeS002G011082F02U : Rat := ((384219632216741490061 : Rat) / 78511046564278445000)
def q11EdgeS002G011082F02LogArgument : Rat := ((147782887248559704009004091117862561783721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082F02AtanArgument : Rat := ((384219632216741490061 : Rat) / 12576226293750000000)
theorem q11EdgeS002G011082F02U_exact : q11EdgeS002G011082X + frequencyEdge 2 = q11EdgeS002G011082F02U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 2 + (5 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (384219632216741490061 : Int) * 78511046564278445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G011082X + frequencyEdge 2) = N3.frac (384219632216741490061) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082F02U = N3.frac (384219632216741490061) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (384219632216741490061 : Int) * 78511046564278445000 = (384219632216741490061 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X + frequencyEdge 2) = q11EdgeS002G011082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082F02LogArgument_exact : q11EdgeS002G011082F02U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082F02LogArgument := by
  have hBridge1 : q11EdgeS002G011082F02U = N3.frac (384219632216741490061) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (384219632216741490061 : Int) * (384219632216741490061 : Int) * (6163984432618298222817103491618025000000 : Int) = (147624725780768095147715028617862561783721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082F02U * q11EdgeS002G011082F02U) = N3.frac (147624725780768095147715028617862561783721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02U ^ 2) = (q11EdgeS002G011082F02U * q11EdgeS002G011082F02U) := pow_two q11EdgeS002G011082F02U
  have hBridge8 : (q11EdgeS002G011082F02U ^ 2) = N3.frac (147624725780768095147715028617862561783721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((147624725780768095147715028617862561783721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (147782887248559704009004091117862561783721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082F02U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (147782887248559704009004091117862561783721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082F02LogArgument = N3.frac (147782887248559704009004091117862561783721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147782887248559704009004091117862561783721 : Int) * 6163984432618298222817103491618025000000 = (147782887248559704009004091117862561783721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082F02U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082F02AtanArgument_exact : q11EdgeS002G011082F02U / q11EdgeS002G011082Y = q11EdgeS002G011082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G011082F02U = N3.frac (384219632216741490061) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (384219632216741490061 : Int) * 15702209312855689 * (12576226293750000000 : Int) = (384219632216741490061 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082F02U / q11EdgeS002G011082Y) = N3.frac (384219632216741490061) (12576226293750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082F02AtanArgument = N3.frac (384219632216741490061) (12576226293750000000) := rfl
  have hInt10 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (384219632216741490061 : Int) * 12576226293750000000 = (384219632216741490061 : Int) * 12576226293750000000 := rfl
  have hBridge13 : (q11EdgeS002G011082F02U / q11EdgeS002G011082Y) = q11EdgeS002G011082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082F02LogK : Int := 5
def q11EdgeS002G011082F02LogDown : Rat := ((823782311041 : Rat) / 1099511627776)
def q11EdgeS002G011082F02LogUp : Rat := ((411891155521 : Rat) / 549755813888)
def q11EdgeS002G011082F02LogY : Rat := ((-275729316735 : Rat) / 1923293938817)
theorem q11EdgeS002G011082F02LogK_exact : logRed q11EdgeS002G011082F02LogArgument = q11EdgeS002G011082F02LogK := by
  have hBridge1 : q11EdgeS002G011082F02LogArgument = N3.frac (147782887248559704009004091117862561783721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1615966987213158766801064509995620766681 : Int) * 147782887248559704009004091117862561783721 + (-38743165184678411400187937881952875081877 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082F02LogArgument.num = (147782887248559704009004091117862561783721 : Int) ∧ q11EdgeS002G011082F02LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (1615966987213158766801064509995620766681) (-38743165184678411400187937881952875081877) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 147782887248559704009004091117862561783721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147782887248559704009004091117862561783721 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147782887248559704009004091117862561783721 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6163984432618298222817103491618025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6163984432618298222817103491618025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6163984432618298222817103491618025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98623750921892771565073655865888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147782887248559704009004091117862561783721 : Int) * 1 * (98623750921892771565073655865888400000000 : Int) = (147782887248559704009004091117862561783721 : Int) * 6163984432618298222817103491618025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082F02LogArgument / pow2z (4 : Int)) = N3.frac (147782887248559704009004091117862561783721) (98623750921892771565073655865888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98623750921892771565073655865888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98623750921892771565073655865888399999999 rfl
  have hInt41 : (4 : Int) * 98623750921892771565073655865888400000000 < (147782887248559704009004091117862561783721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48853658058108025766717649890034085351162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G011082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G011082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147782887248559704009004091117862561783721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G011082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G011082F02LogDown_exact : rdn (q11EdgeS002G011082F02LogArgument / pow2z q11EdgeS002G011082F02LogK) = q11EdgeS002G011082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogArgument = N3.frac (147782887248559704009004091117862561783721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197247501843785543130147311731776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147782887248559704009004091117862561783721 : Int) * 1 * (197247501843785543130147311731776800000000 : Int) = (147782887248559704009004091117862561783721 : Int) * 6163984432618298222817103491618025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F02LogArgument / pow2z q11EdgeS002G011082F02LogK) = N3.frac (147782887248559704009004091117862561783721) (197247501843785543130147311731776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197247501843785543130147311731776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (823782311041 : Int) * 197247501843785543130147311731776800000000 ≤ (147782887248559704009004091117862561783721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163390782722707688467944555480797968234496 rfl
  have hInt18 : (147782887248559704009004091117862561783721 : Int) * 1099511627776 < ((823782311041 : Int)+1) * 197247501843785543130147311731776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33856719121077854662202756250978831765503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082F02LogArgument / pow2z q11EdgeS002G011082F02LogK)) = N3.frac (823782311041) 1099511627776 := root129_rdn_cert (823782311041 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F02LogDown = N3.frac (823782311041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823782311041 : Int) * 1099511627776 = (823782311041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082F02LogArgument / pow2z q11EdgeS002G011082F02LogK)) = q11EdgeS002G011082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F02LogUp_exact : rup (q11EdgeS002G011082F02LogArgument / pow2z q11EdgeS002G011082F02LogK) = q11EdgeS002G011082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G011082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogArgument = N3.frac (147782887248559704009004091117862561783721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197247501843785543130147311731776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147782887248559704009004091117862561783721 : Int) * 1 * (197247501843785543130147311731776800000000 : Int) = (147782887248559704009004091117862561783721 : Int) * 6163984432618298222817103491618025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F02LogArgument / pow2z q11EdgeS002G011082F02LogK) = N3.frac (147782887248559704009004091117862561783721) (197247501843785543130147311731776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197247501843785543130147311731776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((823782311042 : Int)-1) * 197247501843785543130147311731776800000000 < (147782887248559704009004091117862561783721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163390782722707688467944555480797968234495 rfl
  have hInt18 : (147782887248559704009004091117862561783721 : Int) * 1099511627776 ≤ (823782311042 : Int) * 197247501843785543130147311731776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33856719121077854662202756250978831765504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082F02LogArgument / pow2z q11EdgeS002G011082F02LogK)) = N3.frac (823782311042) 1099511627776 := root129_rup_cert (823782311042 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F02LogUp = N3.frac (411891155521) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (823782311042 : Int) * 549755813888 = (411891155521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082F02LogArgument / pow2z q11EdgeS002G011082F02LogK)) = q11EdgeS002G011082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F02LogY_exact : logCoordinate q11EdgeS002G011082F02LogDown = q11EdgeS002G011082F02LogY := by
  have hBridge1 : q11EdgeS002G011082F02LogDown = N3.frac (823782311041) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((823782311041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-275729316735 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082F02LogDown - (1 : Rat)) = N3.frac (-275729316735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((823782311041 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1923293938817 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082F02LogDown + (1 : Rat)) = N3.frac (1923293938817) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-275729316735 : Int) * 1099511627776 * (1923293938817 : Int) = (-275729316735 : Int) * 1099511627776 * (1923293938817 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082F02LogDown - (1 : Rat)) / (q11EdgeS002G011082F02LogDown + (1 : Rat))) = N3.frac (-275729316735) (1923293938817) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082F02LogDown = ((q11EdgeS002G011082F02LogDown - (1 : Rat)) / (q11EdgeS002G011082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082F02LogDown = N3.frac (-275729316735) (1923293938817) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt23 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-275729316735 : Int) * 1923293938817 = (-275729316735 : Int) * 1923293938817 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082F02LogDown = q11EdgeS002G011082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082F02LogH0 : Rat := ((53696940267170305866767820808114042302944770020074226613163647804079109307359883502846927052192847162351807959818153153864348 : Rat) / 53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573)
def q11EdgeS002G011082F02LogH1 : Rat := ((14596805523399582935854782529972023364432744736733525671106808823584417826719509133448442921911744237 : Rat) / 43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071)
def q11EdgeS002G011082F02LogH2 : Rat := ((3955452942149404038377005707644416888090850680000714330753255281312862241888 : Rat) / 19486538827506612840697856183970207951615779244488291314274033426775685160065)
def q11EdgeS002G011082F02LogH3 : Rat := ((152959973844261154086548479177189014412474762143031 : Rat) / 1053594213985125580808636147425535848836432424266317)
def q11EdgeS002G011082F02LogH4 : Rat := ((41373895230956661092496404 : Rat) / 366206897933930803796589411)
def q11EdgeS002G011082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F02LogP1 : Rat := ((76026656107149951060225 : Rat) / 3699059575090210139359489)
def q11EdgeS002G011082F02LogP2 : Rat := ((5780052438834840950826234727408612601577050625 : Rat) / 13683041740066565984527742174357608426447174341121)
def q11EdgeS002G011082F02LogP3 : Rat := ((439438059048589829729866426498601118517204669056607191123247248890625 : Rat) / 50614386564952241144669756322000540134066959076592964452659827082534247169)
def q11EdgeS002G011082F02LogP4 : Rat := ((33409006195680592791027791714213285050074166409502444755738700143391674264912838673812890625 : Rat) / 187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641)
def q11EdgeS002G011082F02LogP5 : Rat := ((2539975024920650492837479134440588555787739676754972067888299743658682917185055343266604109686831922767490712890625 : Rat) / 692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449)
def q11EdgeS002G011082F02LogP6 : Rat := ((193105807740391921929626965132800294718379950457702976232320129149195051352817978286251943586121806659636482787792179327857665293212890625 : Rat) / 2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561)
theorem q11EdgeS002G011082F02LogH6_exact : hsum (q11EdgeS002G011082F02LogY ^ 2) 6 0 = q11EdgeS002G011082F02LogH6 := by
  have hBridge1 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt2 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge6 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge8 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082F02LogH5_exact : hsum (q11EdgeS002G011082F02LogY ^ 2) 5 1 = q11EdgeS002G011082F02LogH5 := by
  have hBridge1 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt2 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge6 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge8 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76026656107149951060225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3699059575090210139359489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH6)) = q11EdgeS002G011082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 5 0 q11EdgeS002G011082F02LogH6 q11EdgeS002G011082F02LogH5 q11EdgeS002G011082F02LogH6_exact hBridge32
theorem q11EdgeS002G011082F02LogH4_exact : hsum (q11EdgeS002G011082F02LogY ^ 2) 4 2 = q11EdgeS002G011082F02LogH4 := by
  have hBridge1 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt2 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge6 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge8 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogH4 = N3.frac (41373895230956661092496404) (366206897933930803796589411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40689655325992311532954379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76026656107149951060225 : Int) * (1 : Int) * (40689655325992311532954379 : Int) = (76026656107149951060225 : Int) * 3699059575090210139359489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH5) = N3.frac (76026656107149951060225) (40689655325992311532954379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40689655325992311532954379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366206897933930803796589411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40689655325992311532954379 + (76026656107149951060225 : Int) * 9) * (366206897933930803796589411 : Int) = (41373895230956661092496404 : Int) * 9 * 40689655325992311532954379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH5)) = N3.frac (41373895230956661092496404) (366206897933930803796589411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366206897933930803796589411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366206897933930803796589411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41373895230956661092496404 : Int) * 366206897933930803796589411 = (41373895230956661092496404 : Int) * 366206897933930803796589411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH5)) = q11EdgeS002G011082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 4 1 q11EdgeS002G011082F02LogH5 q11EdgeS002G011082F02LogH4 q11EdgeS002G011082F02LogH5_exact hBridge32
theorem q11EdgeS002G011082F02LogH3_exact : hsum (q11EdgeS002G011082F02LogY ^ 2) 3 3 = q11EdgeS002G011082F02LogH3 := by
  have hBridge1 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt2 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge6 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge8 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogH3 = N3.frac (152959973844261154086548479177189014412474762143031) (1053594213985125580808636147425535848836432424266317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F02LogH4 = N3.frac (41373895230956661092496404) (366206897933930803796589411) := rfl
  have hInt19 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366206897933930803796589411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150513459140732225829805163917933692690918917752331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76026656107149951060225 : Int) * (41373895230956661092496404 : Int) * (150513459140732225829805163917933692690918917752331 : Int) = (349502100504132608106187894179331674507977770100 : Int) * 3699059575090210139359489 * 366206897933930803796589411 := rfl
  have hBridge23 : ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH4) = N3.frac (349502100504132608106187894179331674507977770100) (150513459140732225829805163917933692690918917752331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150513459140732225829805163917933692690918917752331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1053594213985125580808636147425535848836432424266317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150513459140732225829805163917933692690918917752331 + (349502100504132608106187894179331674507977770100 : Int) * 7) * (1053594213985125580808636147425535848836432424266317 : Int) = (152959973844261154086548479177189014412474762143031 : Int) * 7 * 150513459140732225829805163917933692690918917752331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH4)) = N3.frac (152959973844261154086548479177189014412474762143031) (1053594213985125580808636147425535848836432424266317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1053594213985125580808636147425535848836432424266317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1053594213985125580808636147425535848836432424266317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152959973844261154086548479177189014412474762143031 : Int) * 1053594213985125580808636147425535848836432424266317 = (152959973844261154086548479177189014412474762143031 : Int) * 1053594213985125580808636147425535848836432424266317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH4)) = q11EdgeS002G011082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 3 2 q11EdgeS002G011082F02LogH4 q11EdgeS002G011082F02LogH3 q11EdgeS002G011082F02LogH4_exact hBridge32
theorem q11EdgeS002G011082F02LogH2_exact : hsum (q11EdgeS002G011082F02LogY ^ 2) 2 4 = q11EdgeS002G011082F02LogH2 := by
  have hBridge1 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt2 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge6 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge8 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogH2 = N3.frac (3955452942149404038377005707644416888090850680000714330753255281312862241888) (19486538827506612840697856183970207951615779244488291314274033426775685160065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F02LogH3 = N3.frac (152959973844261154086548479177189014412474762143031) (1053594213985125580808636147425535848836432424266317) := rfl
  have hInt19 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1053594213985125580808636147425535848836432424266317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3897307765501322568139571236794041590323155848897658262854806685355137032013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76026656107149951060225 : Int) * (152959973844261154086548479177189014412474762143031 : Int) * (3897307765501322568139571236794041590323155848897658262854806685355137032013 : Int) = (11629035329616294047486894170075059553538966220611213579689719191545041975 : Int) * 3699059575090210139359489 * 1053594213985125580808636147425535848836432424266317 := rfl
  have hBridge23 : ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH3) = N3.frac (11629035329616294047486894170075059553538966220611213579689719191545041975) (3897307765501322568139571236794041590323155848897658262854806685355137032013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3897307765501322568139571236794041590323155848897658262854806685355137032013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19486538827506612840697856183970207951615779244488291314274033426775685160065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3897307765501322568139571236794041590323155848897658262854806685355137032013 + (11629035329616294047486894170075059553538966220611213579689719191545041975 : Int) * 5) * (19486538827506612840697856183970207951615779244488291314274033426775685160065 : Int) = (3955452942149404038377005707644416888090850680000714330753255281312862241888 : Int) * 5 * 3897307765501322568139571236794041590323155848897658262854806685355137032013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH3)) = N3.frac (3955452942149404038377005707644416888090850680000714330753255281312862241888) (19486538827506612840697856183970207951615779244488291314274033426775685160065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19486538827506612840697856183970207951615779244488291314274033426775685160065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19486538827506612840697856183970207951615779244488291314274033426775685160065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3955452942149404038377005707644416888090850680000714330753255281312862241888 : Int) * 19486538827506612840697856183970207951615779244488291314274033426775685160065 = (3955452942149404038377005707644416888090850680000714330753255281312862241888 : Int) * 19486538827506612840697856183970207951615779244488291314274033426775685160065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH3)) = q11EdgeS002G011082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 2 3 q11EdgeS002G011082F02LogH3 q11EdgeS002G011082F02LogH2 q11EdgeS002G011082F02LogH3_exact hBridge32
theorem q11EdgeS002G011082F02LogH1_exact : hsum (q11EdgeS002G011082F02LogY ^ 2) 1 5 = q11EdgeS002G011082F02LogH1 := by
  have hBridge1 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt2 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge6 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge8 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogH1 = N3.frac (14596805523399582935854782529972023364432744736733525671106808823584417826719509133448442921911744237) (43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F02LogH2 = N3.frac (3955452942149404038377005707644416888090850680000714330753255281312862241888) (19486538827506612840697856183970207951615779244488291314274033426775685160065) := rfl
  have hInt19 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19486538827506612840697856183970207951615779244488291314274033426775685160065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14416373607051098597492963904725604489002615717660822153602341225867932832864196951008573036308321357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76026656107149951060225 : Int) * (3955452942149404038377005707644416888090850680000714330753255281312862241888 : Int) * (14416373607051098597492963904725604489002615717660822153602341225867932832864196951008573036308321357 : Int) = (60143972116161446120606208415472958476709673024234505834822532572161664618437394146623295201140960 : Int) * 3699059575090210139359489 * 19486538827506612840697856183970207951615779244488291314274033426775685160065 := rfl
  have hBridge23 : ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH2) = N3.frac (60143972116161446120606208415472958476709673024234505834822532572161664618437394146623295201140960) (14416373607051098597492963904725604489002615717660822153602341225867932832864196951008573036308321357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14416373607051098597492963904725604489002615717660822153602341225867932832864196951008573036308321357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14416373607051098597492963904725604489002615717660822153602341225867932832864196951008573036308321357 + (60143972116161446120606208415472958476709673024234505834822532572161664618437394146623295201140960 : Int) * 3) * (43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071 : Int) = (14596805523399582935854782529972023364432744736733525671106808823584417826719509133448442921911744237 : Int) * 3 * 14416373607051098597492963904725604489002615717660822153602341225867932832864196951008573036308321357 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH2)) = N3.frac (14596805523399582935854782529972023364432744736733525671106808823584417826719509133448442921911744237) (43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14596805523399582935854782529972023364432744736733525671106808823584417826719509133448442921911744237 : Int) * 43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071 = (14596805523399582935854782529972023364432744736733525671106808823584417826719509133448442921911744237 : Int) * 43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH2)) = q11EdgeS002G011082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 1 4 q11EdgeS002G011082F02LogH2 q11EdgeS002G011082F02LogH1 q11EdgeS002G011082F02LogH2_exact hBridge32
theorem q11EdgeS002G011082F02LogH0_exact : hsum (q11EdgeS002G011082F02LogY ^ 2) 0 6 = q11EdgeS002G011082F02LogH0 := by
  have hBridge1 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt2 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge6 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge8 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F02LogH0 = N3.frac (53696940267170305866767820808114042302944770020074226613163647804079109307359883502846927052192847162351807959818153153864348) (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F02LogH1 = N3.frac (14596805523399582935854782529972023364432744736733525671106808823584417826719509133448442921911744237) (43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071) := rfl
  have hInt19 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (76026656107149951060225 : Int) * (14596805523399582935854782529972023364432744736733525671106808823584417826719509133448442921911744237 : Int) * (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 : Int) = (369915437930149013291862965001669561155234510657613056107957907058176828609372435091478773922351533045818056097072394557775 : Int) * 3699059575090210139359489 * 43249120821153295792478891714176813467007847152982466460807023677603798498592590853025719108924964071 := rfl
  have hBridge23 : ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH1) = N3.frac (369915437930149013291862965001669561155234510657613056107957907058176828609372435091478773922351533045818056097072394557775) (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 + (369915437930149013291862965001669561155234510657613056107957907058176828609372435091478773922351533045818056097072394557775 : Int) * 1) * (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 : Int) = (53696940267170305866767820808114042302944770020074226613163647804079109307359883502846927052192847162351807959818153153864348 : Int) * 1 * 53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH1)) = N3.frac (53696940267170305866767820808114042302944770020074226613163647804079109307359883502846927052192847162351807959818153153864348) (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53696940267170305866767820808114042302944770020074226613163647804079109307359883502846927052192847162351807959818153153864348 : Int) * 53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 = (53696940267170305866767820808114042302944770020074226613163647804079109307359883502846927052192847162351807959818153153864348 : Int) * 53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F02LogY ^ 2) * q11EdgeS002G011082F02LogH1)) = q11EdgeS002G011082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 0 5 q11EdgeS002G011082F02LogH1 q11EdgeS002G011082F02LogH0 q11EdgeS002G011082F02LogH1_exact hBridge32
theorem q11EdgeS002G011082F02LogP0_exact : (q11EdgeS002G011082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F02LogP0 := by
  have hBridge1 : q11EdgeS002G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082F02LogP1_exact : (q11EdgeS002G011082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F02LogP1 := by
  have hBridge1 : q11EdgeS002G011082F02LogP1 = N3.frac (76026656107149951060225) (3699059575090210139359489) := rfl
  have hBridge2 : q11EdgeS002G011082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt4 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge8 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge10 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (76026656107149951060225 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1 * 3699059575090210139359489 := rfl
  have hBridge15 : (q11EdgeS002G011082F02LogP0 * (q11EdgeS002G011082F02LogY ^ 2)) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76026656107149951060225 : Int) * 3699059575090210139359489 = (76026656107149951060225 : Int) * 3699059575090210139359489 := rfl
  have hBridge19 : (q11EdgeS002G011082F02LogP0 * (q11EdgeS002G011082F02LogY ^ 2)) = q11EdgeS002G011082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 0 q11EdgeS002G011082F02LogP0 q11EdgeS002G011082F02LogP1 q11EdgeS002G011082F02LogP0_exact hBridge19
theorem q11EdgeS002G011082F02LogP2_exact : (q11EdgeS002G011082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F02LogP2 := by
  have hBridge1 : q11EdgeS002G011082F02LogP2 = N3.frac (5780052438834840950826234727408612601577050625) (13683041740066565984527742174357608426447174341121) := rfl
  have hBridge2 : q11EdgeS002G011082F02LogP1 = N3.frac (76026656107149951060225) (3699059575090210139359489) := rfl
  have hBridge3 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt4 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge8 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge10 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge9.trans hBridge8
  have hInt11 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13683041740066565984527742174357608426447174341121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76026656107149951060225 : Int) * (76026656107149951060225 : Int) * (13683041740066565984527742174357608426447174341121 : Int) = (5780052438834840950826234727408612601577050625 : Int) * 3699059575090210139359489 * 3699059575090210139359489 := rfl
  have hBridge15 : (q11EdgeS002G011082F02LogP1 * (q11EdgeS002G011082F02LogY ^ 2)) = N3.frac (5780052438834840950826234727408612601577050625) (13683041740066565984527742174357608426447174341121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13683041740066565984527742174357608426447174341121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13683041740066565984527742174357608426447174341121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5780052438834840950826234727408612601577050625 : Int) * 13683041740066565984527742174357608426447174341121 = (5780052438834840950826234727408612601577050625 : Int) * 13683041740066565984527742174357608426447174341121 := rfl
  have hBridge19 : (q11EdgeS002G011082F02LogP1 * (q11EdgeS002G011082F02LogY ^ 2)) = q11EdgeS002G011082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 1 q11EdgeS002G011082F02LogP1 q11EdgeS002G011082F02LogP2 q11EdgeS002G011082F02LogP1_exact hBridge19
theorem q11EdgeS002G011082F02LogP3_exact : (q11EdgeS002G011082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F02LogP3 := by
  have hBridge1 : q11EdgeS002G011082F02LogP3 = N3.frac (439438059048589829729866426498601118517204669056607191123247248890625) (50614386564952241144669756322000540134066959076592964452659827082534247169) := rfl
  have hBridge2 : q11EdgeS002G011082F02LogP2 = N3.frac (5780052438834840950826234727408612601577050625) (13683041740066565984527742174357608426447174341121) := rfl
  have hBridge3 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt4 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge8 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge10 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge9.trans hBridge8
  have hInt11 : (13683041740066565984527742174357608426447174341121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50614386564952241144669756322000540134066959076592964452659827082534247169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5780052438834840950826234727408612601577050625 : Int) * (76026656107149951060225 : Int) * (50614386564952241144669756322000540134066959076592964452659827082534247169 : Int) = (439438059048589829729866426498601118517204669056607191123247248890625 : Int) * 13683041740066565984527742174357608426447174341121 * 3699059575090210139359489 := rfl
  have hBridge15 : (q11EdgeS002G011082F02LogP2 * (q11EdgeS002G011082F02LogY ^ 2)) = N3.frac (439438059048589829729866426498601118517204669056607191123247248890625) (50614386564952241144669756322000540134066959076592964452659827082534247169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50614386564952241144669756322000540134066959076592964452659827082534247169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50614386564952241144669756322000540134066959076592964452659827082534247169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (439438059048589829729866426498601118517204669056607191123247248890625 : Int) * 50614386564952241144669756322000540134066959076592964452659827082534247169 = (439438059048589829729866426498601118517204669056607191123247248890625 : Int) * 50614386564952241144669756322000540134066959076592964452659827082534247169 := rfl
  have hBridge19 : (q11EdgeS002G011082F02LogP2 * (q11EdgeS002G011082F02LogY ^ 2)) = q11EdgeS002G011082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 2 q11EdgeS002G011082F02LogP2 q11EdgeS002G011082F02LogP3 q11EdgeS002G011082F02LogP2_exact hBridge19
theorem q11EdgeS002G011082F02LogP4_exact : (q11EdgeS002G011082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F02LogP4 := by
  have hBridge1 : q11EdgeS002G011082F02LogP4 = N3.frac (33409006195680592791027791714213285050074166409502444755738700143391674264912838673812890625) (187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641) := rfl
  have hBridge2 : q11EdgeS002G011082F02LogP3 = N3.frac (439438059048589829729866426498601118517204669056607191123247248890625) (50614386564952241144669756322000540134066959076592964452659827082534247169) := rfl
  have hBridge3 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt4 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge8 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge10 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge9.trans hBridge8
  have hInt11 : (50614386564952241144669756322000540134066959076592964452659827082534247169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (439438059048589829729866426498601118517204669056607191123247248890625 : Int) * (76026656107149951060225 : Int) * (187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641 : Int) = (33409006195680592791027791714213285050074166409502444755738700143391674264912838673812890625 : Int) * 50614386564952241144669756322000540134066959076592964452659827082534247169 * 3699059575090210139359489 := rfl
  have hBridge15 : (q11EdgeS002G011082F02LogP3 * (q11EdgeS002G011082F02LogY ^ 2)) = N3.frac (33409006195680592791027791714213285050074166409502444755738700143391674264912838673812890625) (187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33409006195680592791027791714213285050074166409502444755738700143391674264912838673812890625 : Int) * 187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641 = (33409006195680592791027791714213285050074166409502444755738700143391674264912838673812890625 : Int) * 187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641 := rfl
  have hBridge19 : (q11EdgeS002G011082F02LogP3 * (q11EdgeS002G011082F02LogY ^ 2)) = q11EdgeS002G011082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 3 q11EdgeS002G011082F02LogP3 q11EdgeS002G011082F02LogP4 q11EdgeS002G011082F02LogP3_exact hBridge19
theorem q11EdgeS002G011082F02LogP5_exact : (q11EdgeS002G011082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F02LogP5 := by
  have hBridge1 : q11EdgeS002G011082F02LogP5 = N3.frac (2539975024920650492837479134440588555787739676754972067888299743658682917185055343266604109686831922767490712890625) (692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449) := rfl
  have hBridge2 : q11EdgeS002G011082F02LogP4 = N3.frac (33409006195680592791027791714213285050074166409502444755738700143391674264912838673812890625) (187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641) := rfl
  have hBridge3 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt4 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge8 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge10 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge9.trans hBridge8
  have hInt11 : (187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33409006195680592791027791714213285050074166409502444755738700143391674264912838673812890625 : Int) * (76026656107149951060225 : Int) * (692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449 : Int) = (2539975024920650492837479134440588555787739676754972067888299743658682917185055343266604109686831922767490712890625 : Int) * 187225631260403877889519011749683175181852152177413274722108327608674452374859700662449000471536641 * 3699059575090210139359489 := rfl
  have hBridge15 : (q11EdgeS002G011082F02LogP4 * (q11EdgeS002G011082F02LogY ^ 2)) = N3.frac (2539975024920650492837479134440588555787739676754972067888299743658682917185055343266604109686831922767490712890625) (692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2539975024920650492837479134440588555787739676754972067888299743658682917185055343266604109686831922767490712890625 : Int) * 692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449 = (2539975024920650492837479134440588555787739676754972067888299743658682917185055343266604109686831922767490712890625 : Int) * 692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449 := rfl
  have hBridge19 : (q11EdgeS002G011082F02LogP4 * (q11EdgeS002G011082F02LogY ^ 2)) = q11EdgeS002G011082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 4 q11EdgeS002G011082F02LogP4 q11EdgeS002G011082F02LogP5 q11EdgeS002G011082F02LogP4_exact hBridge19
theorem q11EdgeS002G011082F02LogP6_exact : (q11EdgeS002G011082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F02LogP6 := by
  have hBridge1 : q11EdgeS002G011082F02LogP6 = N3.frac (193105807740391921929626965132800294718379950457702976232320129149195051352817978286251943586121806659636482787792179327857665293212890625) (2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561) := rfl
  have hBridge2 : q11EdgeS002G011082F02LogP5 = N3.frac (2539975024920650492837479134440588555787739676754972067888299743658682917185055343266604109686831922767490712890625) (692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449) := rfl
  have hBridge3 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hInt4 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge8 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge10 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge9.trans hBridge8
  have hInt11 : (692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2539975024920650492837479134440588555787739676754972067888299743658682917185055343266604109686831922767490712890625 : Int) * (76026656107149951060225 : Int) * (2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561 : Int) = (193105807740391921929626965132800294718379950457702976232320129149195051352817978286251943586121806659636482787792179327857665293212890625 : Int) * 692558764016105933162025426533926918724539422200215760481242725935336785438318325555265562055460982198779089658715334536449 * 3699059575090210139359489 := rfl
  have hBridge15 : (q11EdgeS002G011082F02LogP5 * (q11EdgeS002G011082F02LogY ^ 2)) = N3.frac (193105807740391921929626965132800294718379950457702976232320129149195051352817978286251943586121806659636482787792179327857665293212890625) (2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (193105807740391921929626965132800294718379950457702976232320129149195051352817978286251943586121806659636482787792179327857665293212890625 : Int) * 2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561 = (193105807740391921929626965132800294718379950457702976232320129149195051352817978286251943586121806659636482787792179327857665293212890625 : Int) * 2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561 := rfl
  have hBridge19 : (q11EdgeS002G011082F02LogP5 * (q11EdgeS002G011082F02LogY ^ 2)) = q11EdgeS002G011082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02LogY ^ 2) 5 q11EdgeS002G011082F02LogP5 q11EdgeS002G011082F02LogP6 q11EdgeS002G011082F02LogP5_exact hBridge19
def q11EdgeS002G011082F02LogPositive : QI := ⟨((436646417581 : Rat) / 137438953472), ((1746585670349 : Rat) / 549755813888)⟩
theorem q11EdgeS002G011082F02LogPositive_exact : logPos q11EdgeS002G011082F02LogArgument q11EdgeS002G011082F02LogK = q11EdgeS002G011082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082F02LogArgument q11EdgeS002G011082F02LogK q11EdgeS002G011082F02LogDown q11EdgeS002G011082F02LogUp q11EdgeS002G011082F02LogY q11EdgeS002G011082F02LogH0 q11EdgeS002G011082F02LogP6 q11EdgeS002G011082F02LogPositive
    q11EdgeS002G011082F02LogDown_exact q11EdgeS002G011082F02LogUp_exact q11EdgeS002G011082F02LogY_exact q11EdgeS002G011082F02LogH0_exact q11EdgeS002G011082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F02LogDown = N3.frac (823782311041) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082F02LogUp = N3.frac (411891155521) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G011082F02LogY = N3.frac (-275729316735) (1923293938817) := rfl
  have hBridge7 : q11EdgeS002G011082F02LogH0 = N3.frac (53696940267170305866767820808114042302944770020074226613163647804079109307359883502846927052192847162351807959818153153864348) (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573) := rfl
  have hBridge8 : q11EdgeS002G011082F02LogP6 = N3.frac (193105807740391921929626965132800294718379950457702976232320129149195051352817978286251943586121806659636482787792179327857665293212890625) (2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (823782311041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823782311040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1923293938817 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923293938816 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-275729316735 : Int) * 1 < (0 : Int) * 1923293938817 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275729316734 rfl
  have hBridge16 : q11EdgeS002G011082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082F02LogY) = N3.frac (275729316735) (1923293938817) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-275729316735) (1923293938817))
  have hInt18 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-275729316735 : Int) * (53696940267170305866767820808114042302944770020074226613163647804079109307359883502846927052192847162351807959818153153864348 : Int) * (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 : Int) = (-14805820650626976788524853174306200428149847316076778738031165765758915955205719784989181623395521431529547624452593703964601998916263780 : Int) * 1923293938817 * 53327024829240156853475957843112372741789535509416613557055689897020932478750511067755448278270495629305989903721080759306573 := rfl
  have hBridge22 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0) = N3.frac (-14805820650626976788524853174306200428149847316076778738031165765758915955205719784989181623395521431529547624452593703964601998916263780) (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14805820650626976788524853174306200428149847316076778738031165765758915955205719784989181623395521431529547624452593703964601998916263780 : Int) * (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 : Int) = (-29611641301253953577049706348612400856299694632153557476062331531517831910411439569978363246791042863059095248905187407929203997832527560 : Int) * 1 * 102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) = N3.frac (-29611641301253953577049706348612400856299694632153557476062331531517831910411439569978363246791042863059095248905187407929203997832527560) (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4927125430089005404698038948349336373860878251653796682818087887283651474536459114013430302840476868891705012301358702293531238011855133991360737218522579614337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275729316735 : Int) * (193105807740391921929626965132800294718379950457702976232320129149195051352817978286251943586121806659636482787792179327857665293212890625 : Int) * (4927125430089005404698038948349336373860878251653796682818087887283651474536459114013430302840476868891705012301358702293531238011855133991360737218522579614337 : Int) = (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375 : Int) * 1923293938817 * 2561816127346417928893828552400438360113897531267912933947074615200545343744339076773144426724033002311771467462838440754442929001461481753584514561 := rfl
  have hBridge32 : ((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) = N3.frac (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375) (4927125430089005404698038948349336373860878251653796682818087887283651474536459114013430302840476868891705012301358702293531238011855133991360737218522579614337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1923293938817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-275729316735 : Int) * (-275729316735 : Int) * (3699059575090210139359489 : Int) = (76026656107149951060225 : Int) * 1923293938817 * 1923293938817 := rfl
  have hBridge37 : (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) = N3.frac (76026656107149951060225) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082F02LogY ^ 2) = (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogY) := pow_two q11EdgeS002G011082F02LogY
  have hBridge39 : (q11EdgeS002G011082F02LogY ^ 2) = N3.frac (76026656107149951060225) (3699059575090210139359489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3699059575090210139359489 - (76026656107149951060225 : Int) * 1) * (3699059575090210139359489 : Int) = (3623032918983060188299264 : Int) * 1 * 3699059575090210139359489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2)) = N3.frac (3623032918983060188299264) (3699059575090210139359489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4927125430089005404698038948349336373860878251653796682818087887283651474536459114013430302840476868891705012301358702293531238011855133991360737218522579614337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3699059575090210139359489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4825858374756155082379928117846441716324419463909877268451067654932857240353364326415998624234315699305448858680088763867559584366206247996029165131662897446912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3623032918983060188299264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375 : Int) * 3699059575090210139359489 * (4825858374756155082379928117846441716324419463909877268451067654932857240353364326415998624234315699305448858680088763867559584366206247996029165131662897446912 : Int) = (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375 : Int) * 4927125430089005404698038948349336373860878251653796682818087887283651474536459114013430302840476868891705012301358702293531238011855133991360737218522579614337 * (3623032918983060188299264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))) = N3.frac (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375) (4825858374756155082379928117846441716324419463909877268451067654932857240353364326415998624234315699305448858680088763867559584366206247996029165131662897446912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4825858374756155082379928117846441716324419463909877268451067654932857240353364326415998624234315699305448858680088763867559584366206247996029165131662897446912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375 : Int) * (2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456 : Int) = (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375 : Int) * 1 * 4825858374756155082379928117846441716324419463909877268451067654932857240353364326415998624234315699305448858680088763867559584366206247996029165131662897446912 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2)))) = N3.frac (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375) (2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G011082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G011082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G011082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((411891155521 : Int) * 1099511627776 - (823782311041 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G011082F02LogUp - q11EdgeS002G011082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (823782311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (823782311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (823782311041 : Int) = (1 : Int) * 1099511627776 * (823782311041 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082F02LogUp - q11EdgeS002G011082F02LogDown) / q11EdgeS002G011082F02LogDown) = N3.frac (1) (823782311041) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29611641301253953577049706348612400856299694632153557476062331531517831910411439569978363246791042863059095248905187407929203997832527560 : Int) * 2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456 - (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375 : Int) * 102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141) * (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) = (-53641975613880586877165982437313517898950941908231086182841552110967696622735296061850689860234430298580552195385143448774731324437465480536674120327333761279795 : Int) * 102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 * 2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) = N3.frac (-53641975613880586877165982437313517898950941908231086182841552110967696622735296061850689860234430298580552195385143448774731324437465480536674120327333761279795) (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53641975613880586877165982437313517898950941908231086182841552110967696622735296061850689860234430298580552195385143448774731324437465480536674120327333761279795 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112) * (17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 : Int) = (56293136948400160366431704396567360530472407721120781680135411624154864171037882597188877957601850155300734824825337637397696462551723669562528362567990729028251511940088438077 : Int) * 185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) + ((q11EdgeS002G011082F02LogK : Rat) * L2.lo)) = N3.frac (56293136948400160366431704396567360530472407721120781680135411624154864171037882597188877957601850155300734824825337637397696462551723669562528362567990729028251511940088438077) (17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29611641301253953577049706348612400856299694632153557476062331531517831910411439569978363246791042863059095248905187407929203997832527560 : Int) * 2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456 + (53244932425818538894769505849498693799905532985825592154113573834094508384755738569692314649067131378745340102556525605246785602629913764925537109375 : Int) * 102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141) * (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) = (-53641975605680867283589927447519013998128143063045634103024410919234206252284741770598306120501813842624213963058361072981026381229460497731667400528801046436045 : Int) * 102563543629221258107948672097691439104903061447138765281967198783462702341354273586155128482426382611446700458058952018522891914807944141 * 2412929187378077541189964058923220858162209731954938634225533827466428620176682163207999312117157849652724429340044381933779792183103123998014582565831448723456 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) = N3.frac (-53641975605680867283589927447519013998128143063045634103024410919234206252284741770598306120501813842624213963058361072981026381229460497731667400528801046436045) (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (823782311041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53641975605680867283589927447519013998128143063045634103024410919234206252284741770598306120501813842624213963058361072981026381229460497731667400528801046436045 : Int) * 823782311041 + (1 : Int) * 185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112) * (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) = (-53641975605455327665977447727315947433363362289641610211995552331248353151577053684996053712999798910034287857947962786279217014926950926146928616167027062315213 : Int) * 185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 * 823782311041 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) + ((q11EdgeS002G011082F02LogUp - q11EdgeS002G011082F02LogDown) / q11EdgeS002G011082F02LogDown)) = N3.frac (-53641975605455327665977447727315947433363362289641610211995552331248353151577053684996053712999798910034287857947962786279217014926950926146928616167027062315213) (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53641975605455327665977447727315947433363362289641610211995552331248353151577053684996053712999798910034287857947962786279217014926950926146928616167027062315213 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112) * (17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 : Int) = (56293136949203655698397867311524228732581335999211727496293558532583246552985883781693311700697501211722142912803918725903614318272857058218596279833959185459050768673777279683 : Int) * 185795547428111970671627232537088006078490149360530274835366104714915003753604526567015947033021154423259781059183417408901043998098940547847122857569021551706112 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) + ((q11EdgeS002G011082F02LogUp - q11EdgeS002G011082F02LogDown) / q11EdgeS002G011082F02LogDown)) + ((q11EdgeS002G011082F02LogK : Rat) * L2.hi)) = N3.frac (56293136949203655698397867311524228732581335999211727496293558532583246552985883781693311700697501211722142912803918725903614318272857058218596279833959185459050768673777279683) (17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3493171340648 : Int) * 17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 ≤ (56293136948400160366431704396567360530472407721120781680135411624154864171037882597188877957601850155300734824825337637397696462551723669562528362567990729028251511940088438077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102148772813240746888929528458445373716977151672399174082558906048860322065650066836940184970170596615355492973802617815520174676704429430367003670224446779738339439649226752 rfl
  have hInt115 : (56293136948400160366431704396567360530472407721120781680135411624154864171037882597188877957601850155300734824825337637397696462551723669562528362567990729028251511940088438077 : Int) * 1099511627776 < ((3493171340648 : Int)+1) * 17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17616695395669727647545735439754445830973016645680417868779961761495981802263394901483519851595720137414393524663776099311425702217191725721679472462075124420261660560350773247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) + ((q11EdgeS002G011082F02LogK : Rat) * L2.lo))) = N3.frac (3493171340648) 1099511627776 := root129_rdn_cert (3493171340648 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3493171340698 : Int)-1) * 17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 < (56293136949203655698397867311524228732581335999211727496293558532583246552985883781693311700697501211722142912803918725903614318272857058218596279833959185459050768673777279683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15331244877681062596621559817909063450519913172845314003651772890558536393988499379374292705637948856459163674684110831482058691731881559695162732485771329928885510740543275007 rfl
  have hInt119 : (56293136949203655698397867311524228732581335999211727496293558532583246552985883781693311700697501211722142912803918725903614318272857058218596279833959185459050768673777279683 : Int) * 1099511627776 ≤ (3493171340698 : Int) * 17718844168482968394434664968212891204689993797352817042862520667544842124329044968320460036565890734029749017637578717126945876893896155152046476132299571200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2387599290801905797813105150303827754170080624507503039210747776986305730340545588946167330927941877570585342953467885644887185162014595456883743646528241271114489259456724992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) + ((q11EdgeS002G011082F02LogUp - q11EdgeS002G011082F02LogDown) / q11EdgeS002G011082F02LogDown)) + ((q11EdgeS002G011082F02LogK : Rat) * L2.hi))) = N3.frac (3493171340698) 1099511627776 := root129_rup_cert (3493171340698 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082F02LogPositive.lo = N3.frac (436646417581) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G011082F02LogPositive.hi = N3.frac (1746585670349) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3493171340648 : Int) * 137438953472 = (436646417581 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) + ((q11EdgeS002G011082F02LogK : Rat) * L2.lo))) = q11EdgeS002G011082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3493171340698 : Int) * 549755813888 = (1746585670349 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082F02LogY * q11EdgeS002G011082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F02LogY) * q11EdgeS002G011082F02LogP6) / ((1 : Rat) - (q11EdgeS002G011082F02LogY ^ 2))))) + ((q11EdgeS002G011082F02LogUp - q11EdgeS002G011082F02LogDown) / q11EdgeS002G011082F02LogDown)) + ((q11EdgeS002G011082F02LogK : Rat) * L2.hi))) = q11EdgeS002G011082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082F02LogValue : QI := ⟨((436646417581 : Rat) / 137438953472), ((1746585670349 : Rat) / 549755813888)⟩
theorem q11EdgeS002G011082F02LogValue_exact : logI q11EdgeS002G011082F02LogArgument = q11EdgeS002G011082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082F02LogArgument q11EdgeS002G011082F02LogK q11EdgeS002G011082F02LogPositive q11EdgeS002G011082F02LogValue q11EdgeS002G011082F02LogK_exact q11EdgeS002G011082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F02LogArgument = N3.frac (147782887248559704009004091117862561783721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (147782887248559704009004091117862561783721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147782887248559704009004091117862561783720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F02LogPositive.lo = N3.frac (436646417581) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G011082F02LogPositive.hi = N3.frac (1746585670349) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G011082F02LogValue.lo = N3.frac (436646417581) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G011082F02LogValue.hi = N3.frac (1746585670349) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (436646417581 : Int) * 137438953472 = (436646417581 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G011082F02LogPositive.lo = q11EdgeS002G011082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1746585670349 : Int) * 549755813888 = (1746585670349 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G011082F02LogPositive.hi = q11EdgeS002G011082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082F02AtanMagnitude : Rat := ((384219632216741490061 : Rat) / 12576226293750000000)
def q11EdgeS002G011082F02AtanReduced : Rat := ((12576226293750000000 : Rat) / 384219632216741490061)
def q11EdgeS002G011082F02AtanRatio : Rat := ((12576226293750000000 : Rat) / 384219632216741490061)
def q11EdgeS002G011082F02AtanDown : Rat := ((17994534745 : Rat) / 549755813888)
def q11EdgeS002G011082F02AtanUp : Rat := ((35989069491 : Rat) / 1099511627776)
def q11EdgeS002G011082F02AtanIndex : Nat := 0
theorem q11EdgeS002G011082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082F02AtanArgument = q11EdgeS002G011082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082F02AtanArgument = N3.frac (384219632216741490061) (12576226293750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (0 : Int) * 12576226293750000000 ≤ (384219632216741490061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384219632216741490061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082F02AtanMagnitude = N3.frac (384219632216741490061) (12576226293750000000) := rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384219632216741490061 : Int) * 12576226293750000000 = (384219632216741490061 : Int) * 12576226293750000000 := rfl
  have hBridge11 : q11EdgeS002G011082F02AtanArgument = q11EdgeS002G011082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082F02AtanMagnitude = q11EdgeS002G011082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G011082F02AtanMagnitude = N3.frac (384219632216741490061) (12576226293750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (1 : Int) * 12576226293750000000 < (384219632216741490061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371643405922991490060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12576226293750000000 * (384219632216741490061 : Int) = (12576226293750000000 : Int) * 1 * (384219632216741490061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082F02AtanMagnitude) = N3.frac (12576226293750000000) (384219632216741490061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082F02AtanReduced = N3.frac (12576226293750000000) (384219632216741490061) := rfl
  have hInt14 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12576226293750000000 : Int) * 384219632216741490061 = (12576226293750000000 : Int) * 384219632216741490061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082F02AtanMagnitude) = q11EdgeS002G011082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082F02AtanIndex_exact : atIdx q11EdgeS002G011082F02AtanReduced = q11EdgeS002G011082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G011082F02AtanReduced = N3.frac (12576226293750000000) (384219632216741490061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (384219632216741490061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384219632216741490060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12576226293750000000 : Int) * 8 < (1 : Int) * 384219632216741490061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 283609821866741490060 rfl
  have hBridge13 : q11EdgeS002G011082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082F02AtanIndex]
theorem q11EdgeS002G011082F02AtanRatio_exact : (q11EdgeS002G011082F02AtanReduced - (q11EdgeS002G011082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082F02AtanReduced * ((q11EdgeS002G011082F02AtanIndex : Rat) / 4)) = q11EdgeS002G011082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G011082F02AtanReduced = N3.frac (12576226293750000000) (384219632216741490061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12576226293750000000 : Int) * 1 - (0 : Int) * 384219632216741490061) * (384219632216741490061 : Int) = (12576226293750000000 : Int) * 384219632216741490061 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082F02AtanReduced - ((q11EdgeS002G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12576226293750000000) (384219632216741490061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12576226293750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 384219632216741490061 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082F02AtanReduced * ((q11EdgeS002G011082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082F02AtanReduced * ((q11EdgeS002G011082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12576226293750000000 : Int) * 1 * (384219632216741490061 : Int) = (12576226293750000000 : Int) * 384219632216741490061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F02AtanReduced - ((q11EdgeS002G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F02AtanReduced * ((q11EdgeS002G011082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12576226293750000000) (384219632216741490061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082F02AtanRatio = N3.frac (12576226293750000000) (384219632216741490061) := rfl
  have hInt35 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (384219632216741490061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12576226293750000000 : Int) * 384219632216741490061 = (12576226293750000000 : Int) * 384219632216741490061 := rfl
  have hBridge38 : ((q11EdgeS002G011082F02AtanReduced - ((q11EdgeS002G011082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F02AtanReduced * ((q11EdgeS002G011082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082F02AtanDown_exact : rdn q11EdgeS002G011082F02AtanRatio = q11EdgeS002G011082F02AtanDown := by
  have hBridge1 : q11EdgeS002G011082F02AtanRatio = N3.frac (12576226293750000000) (384219632216741490061) := rfl
  have hInt2 : 0 < (384219632216741490061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (35989069490 : Int) * 384219632216741490061 ≤ (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 249841808028526661110 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 < ((35989069490 : Int)+1) * 384219632216741490061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134377824188214828950 rfl
  have hBridge5 : (rdn q11EdgeS002G011082F02AtanRatio) = N3.frac (35989069490) 1099511627776 := root129_rdn_cert (35989069490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35989069490 : Int) * 549755813888 = (17994534745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082F02AtanRatio) = q11EdgeS002G011082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082F02AtanUp_exact : rup q11EdgeS002G011082F02AtanRatio = q11EdgeS002G011082F02AtanUp := by
  have hBridge1 : q11EdgeS002G011082F02AtanRatio = N3.frac (12576226293750000000) (384219632216741490061) := rfl
  have hInt2 : 0 < (384219632216741490061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((35989069491 : Int)-1) * 384219632216741490061 < (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249841808028526661109 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 ≤ (35989069491 : Int) * 384219632216741490061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134377824188214828951 rfl
  have hBridge5 : (rup q11EdgeS002G011082F02AtanRatio) = N3.frac (35989069491) 1099511627776 := root129_rup_cert (35989069491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F02AtanUp = N3.frac (35989069491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35989069491 : Int) * 1099511627776 = (35989069491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082F02AtanRatio) = q11EdgeS002G011082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082F02AtanH0 : Rat := ((158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587 : Rat) / (63 * 2 ^ 390))
def q11EdgeS002G011082F02AtanH1 : Rat := ((175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181 : Rat) / (63 * 2 ^ 312))
def q11EdgeS002G011082F02AtanH2 : Rat := ((1737910202760174785190100508311979046727699982780922217485884648463703967 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G011082F02AtanH3 : Rat := ((821410226738580810306358696033375276494324148349 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G011082F02AtanH4 : Rat := ((301966524946729920046069 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G011082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F02AtanP1 : Rat := ((323803280689012215025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G011082F02AtanP2 : Rat := ((104848564584967230845058396453656835750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G011082F02AtanP3 : Rat := ((33950309188146169767027122104828639726482338211770739778140625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G011082F02AtanP4 : Rat := ((10993221495528044624508419891153062992072405281042006151021761618269549107187890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G011082F02AtanP5 : Rat := ((3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G011082F02AtanP6 : Rat := ((1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G011082F02AtanH6_exact : hsum (-q11EdgeS002G011082F02AtanDown ^ 2) 6 0 = q11EdgeS002G011082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge8 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (-323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082F02AtanH5_exact : hsum (-q11EdgeS002G011082F02AtanDown ^ 2) 5 1 = q11EdgeS002G011082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge8 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (-323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-323803280689012215025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH6)) = q11EdgeS002G011082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F02AtanDown ^ 2) 5 0 q11EdgeS002G011082F02AtanH6 q11EdgeS002G011082F02AtanH5 q11EdgeS002G011082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c630105a15eb09d6 : q11EdgeS002G011082F02AtanH4 = N3.frac (301966524946729920046069) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanH4_exact : hsum (-q11EdgeS002G011082F02AtanDown ^ 2) 4 2 = q11EdgeS002G011082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge8 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (-323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F02AtanH4 = N3.frac (301966524946729920046069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c630105a15eb09d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-323803280689012215025 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-29436661880819292275 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH5) = N3.frac (-29436661880819292275) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-29436661880819292275 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301966524946729920046069 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH5)) = N3.frac (301966524946729920046069) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301966524946729920046069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301966524946729920046069 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH5)) = q11EdgeS002G011082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F02AtanDown ^ 2) 4 1 q11EdgeS002G011082F02AtanH5 q11EdgeS002G011082F02AtanH4 q11EdgeS002G011082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c670731ddcbe3d4e : q11EdgeS002G011082F02AtanH3 = N3.frac (821410226738580810306358696033375276494324148349) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanH3_exact : hsum (-q11EdgeS002G011082F02AtanDown ^ 2) 3 3 = q11EdgeS002G011082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge8 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (-323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F02AtanH3 = N3.frac (821410226738580810306358696033375276494324148349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c670731ddcbe3d4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F02AtanH4 = N3.frac (301966524946729920046069) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c630105a15eb09d6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-323803280689012215025 : Int) * (301966524946729920046069 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-97777751436011597602003195647703151733986725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH4) = N3.frac (-97777751436011597602003195647703151733986725) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-97777751436011597602003195647703151733986725 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (821410226738580810306358696033375276494324148349 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH4)) = N3.frac (821410226738580810306358696033375276494324148349) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (821410226738580810306358696033375276494324148349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (821410226738580810306358696033375276494324148349 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH4)) = q11EdgeS002G011082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F02AtanDown ^ 2) 3 2 q11EdgeS002G011082F02AtanH4 q11EdgeS002G011082F02AtanH3 q11EdgeS002G011082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fa9c440b654bde4e : q11EdgeS002G011082F02AtanH2 = N3.frac (1737910202760174785190100508311979046727699982780922217485884648463703967) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanH2_exact : hsum (-q11EdgeS002G011082F02AtanDown ^ 2) 2 4 = q11EdgeS002G011082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge8 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (-323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F02AtanH2 = N3.frac (1737910202760174785190100508311979046727699982780922217485884648463703967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fa9c440b654bde4e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F02AtanH3 = N3.frac (821410226738580810306358696033375276494324148349) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c670731ddcbe3d4e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-323803280689012215025 : Int) * (821410226738580810306358696033375276494324148349 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-265975326209457848691593796366273457995895641203038883014291186743725 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH3) = N3.frac (-265975326209457848691593796366273457995895641203038883014291186743725) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-265975326209457848691593796366273457995895641203038883014291186743725 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1737910202760174785190100508311979046727699982780922217485884648463703967 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH3)) = N3.frac (1737910202760174785190100508311979046727699982780922217485884648463703967) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1737910202760174785190100508311979046727699982780922217485884648463703967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1737910202760174785190100508311979046727699982780922217485884648463703967 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH3)) = q11EdgeS002G011082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F02AtanDown ^ 2) 2 3 q11EdgeS002G011082F02AtanH3 q11EdgeS002G011082F02AtanH2 q11EdgeS002G011082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_142d9fdae0373b04 : q11EdgeS002G011082F02AtanH1 = N3.frac (175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181) (((63 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanH1_exact : hsum (-q11EdgeS002G011082F02AtanDown ^ 2) 1 5 = q11EdgeS002G011082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge8 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (-323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F02AtanH1 = N3.frac (175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_142d9fdae0373b04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F02AtanH2 = N3.frac (1737910202760174785190100508311979046727699982780922217485884648463703967) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fa9c440b654bde4e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-323803280689012215025 : Int) * (1737910202760174785190100508311979046727699982780922217485884648463703967 : Int) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (-112548205039330201427236973144214159111223525601529335721268075851275694754646378723709900835 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH2) = N3.frac (-112548205039330201427236973144214159111223525601529335721268075851275694754646378723709900835) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 312 : Nat) : Int) + (-112548205039330201427236973144214159111223525601529335721268075851275694754646378723709900835 : Int) * 3) * (((63 * 2 ^ 312 : Nat) : Int) : Int) = (175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181 : Int) * 3 * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH2)) = N3.frac (175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181) (((63 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181 : Int) * ((63 * 2 ^ 312 : Nat) : Int) = (175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181 : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH2)) = q11EdgeS002G011082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F02AtanDown ^ 2) 1 4 q11EdgeS002G011082F02AtanH2 q11EdgeS002G011082F02AtanH1 q11EdgeS002G011082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ac10b81d53754110 : q11EdgeS002G011082F02AtanH0 = N3.frac (158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587) (((63 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanH0_exact : hsum (-q11EdgeS002G011082F02AtanDown ^ 2) 0 6 = q11EdgeS002G011082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge8 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (-323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F02AtanH0 = N3.frac (158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac10b81d53754110
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F02AtanH1 = N3.frac (175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181) (((63 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_142d9fdae0373b04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-323803280689012215025 : Int) * (175105138335347824995039387361076857741891881823967643198996988815815186185688523740347398793181 : Int) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (-56699618258488944900956783510355378791692539961980850711302400663154065283026606230316386765759108639166652675744525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH1) = N3.frac (-56699618258488944900956783510355378791692539961980850711302400663154065283026606230316386765759108639166652675744525) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 390 : Nat) : Int) + (-56699618258488944900956783510355378791692539961980850711302400663154065283026606230316386765759108639166652675744525 : Int) * 1) * (((63 * 2 ^ 390 : Nat) : Int) : Int) = (158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587 : Int) * 1 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH1)) = N3.frac (158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587) (((63 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) = (158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587 : Int) * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F02AtanDown ^ 2)) * q11EdgeS002G011082F02AtanH1)) = q11EdgeS002G011082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F02AtanDown ^ 2) 0 5 q11EdgeS002G011082F02AtanH1 q11EdgeS002G011082F02AtanH0 q11EdgeS002G011082F02AtanH1_exact hBridge33
theorem q11EdgeS002G011082F02AtanP0_exact : (q11EdgeS002G011082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe40ef21e5f17f75 : q11EdgeS002G011082F02AtanP1 = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanP1_exact : (q11EdgeS002G011082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G011082F02AtanP1 = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe40ef21e5f17f75
  have hBridge2 : q11EdgeS002G011082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge10 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (323803280689012215025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F02AtanP0 * (q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323803280689012215025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (323803280689012215025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F02AtanP0 * (q11EdgeS002G011082F02AtanDown ^ 2)) = q11EdgeS002G011082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02AtanDown ^ 2) 0 q11EdgeS002G011082F02AtanP0 q11EdgeS002G011082F02AtanP1 q11EdgeS002G011082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a98d987aa050fff4 : q11EdgeS002G011082F02AtanP2 = N3.frac (104848564584967230845058396453656835750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanP2_exact : (q11EdgeS002G011082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G011082F02AtanP2 = N3.frac (104848564584967230845058396453656835750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a98d987aa050fff4
  have hBridge2 : q11EdgeS002G011082F02AtanP1 = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe40ef21e5f17f75
  have hBridge3 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge10 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323803280689012215025 : Int) * (323803280689012215025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (104848564584967230845058396453656835750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F02AtanP1 * (q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (104848564584967230845058396453656835750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104848564584967230845058396453656835750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (104848564584967230845058396453656835750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F02AtanP1 * (q11EdgeS002G011082F02AtanDown ^ 2)) = q11EdgeS002G011082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02AtanDown ^ 2) 1 q11EdgeS002G011082F02AtanP1 q11EdgeS002G011082F02AtanP2 q11EdgeS002G011082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cedb21ae5eed6d38 : q11EdgeS002G011082F02AtanP3 = N3.frac (33950309188146169767027122104828639726482338211770739778140625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanP3_exact : (q11EdgeS002G011082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G011082F02AtanP3 = N3.frac (33950309188146169767027122104828639726482338211770739778140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cedb21ae5eed6d38
  have hBridge2 : q11EdgeS002G011082F02AtanP2 = N3.frac (104848564584967230845058396453656835750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a98d987aa050fff4
  have hBridge3 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge10 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (104848564584967230845058396453656835750625 : Int) * (323803280689012215025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (33950309188146169767027122104828639726482338211770739778140625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F02AtanP2 * (q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (33950309188146169767027122104828639726482338211770739778140625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33950309188146169767027122104828639726482338211770739778140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (33950309188146169767027122104828639726482338211770739778140625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F02AtanP2 * (q11EdgeS002G011082F02AtanDown ^ 2)) = q11EdgeS002G011082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02AtanDown ^ 2) 2 q11EdgeS002G011082F02AtanP2 q11EdgeS002G011082F02AtanP3 q11EdgeS002G011082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4fa5b92ab4d20e34 : q11EdgeS002G011082F02AtanP4 = N3.frac (10993221495528044624508419891153062992072405281042006151021761618269549107187890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanP4_exact : (q11EdgeS002G011082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G011082F02AtanP4 = N3.frac (10993221495528044624508419891153062992072405281042006151021761618269549107187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4fa5b92ab4d20e34
  have hBridge2 : q11EdgeS002G011082F02AtanP3 = N3.frac (33950309188146169767027122104828639726482338211770739778140625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cedb21ae5eed6d38
  have hBridge3 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge10 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33950309188146169767027122104828639726482338211770739778140625 : Int) * (323803280689012215025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10993221495528044624508419891153062992072405281042006151021761618269549107187890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F02AtanP3 * (q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (10993221495528044624508419891153062992072405281042006151021761618269549107187890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10993221495528044624508419891153062992072405281042006151021761618269549107187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10993221495528044624508419891153062992072405281042006151021761618269549107187890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F02AtanP3 * (q11EdgeS002G011082F02AtanDown ^ 2)) = q11EdgeS002G011082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02AtanDown ^ 2) 3 q11EdgeS002G011082F02AtanP3 q11EdgeS002G011082F02AtanP4 q11EdgeS002G011082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f1dc44b734bd03d2 : q11EdgeS002G011082F02AtanP5 = N3.frac (3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanP5_exact : (q11EdgeS002G011082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G011082F02AtanP5 = N3.frac (3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1dc44b734bd03d2
  have hBridge2 : q11EdgeS002G011082F02AtanP4 = N3.frac (10993221495528044624508419891153062992072405281042006151021761618269549107187890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4fa5b92ab4d20e34
  have hBridge3 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge10 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10993221495528044624508419891153062992072405281042006151021761618269549107187890625 : Int) * (323803280689012215025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F02AtanP4 * (q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F02AtanP4 * (q11EdgeS002G011082F02AtanDown ^ 2)) = q11EdgeS002G011082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02AtanDown ^ 2) 4 q11EdgeS002G011082F02AtanP4 q11EdgeS002G011082F02AtanP5 q11EdgeS002G011082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15637ebc6efa6310 : q11EdgeS002G011082F02AtanP6 = N3.frac (1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanP6_exact : (q11EdgeS002G011082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G011082F02AtanP6 = N3.frac (1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15637ebc6efa6310
  have hBridge2 : q11EdgeS002G011082F02AtanP5 = N3.frac (3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f1dc44b734bd03d2
  have hBridge3 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17994534745 : Int) * (17994534745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (323803280689012215025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F02AtanDown ^ 2) = (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanDown) := pow_two q11EdgeS002G011082F02AtanDown
  have hBridge10 : (q11EdgeS002G011082F02AtanDown ^ 2) = N3.frac (323803280689012215025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3559641185592950074296415907112195569845800160971885387351282061558966564609941098507789668388681640625 : Int) * (323803280689012215025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F02AtanP5 * (q11EdgeS002G011082F02AtanDown ^ 2)) = N3.frac (1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F02AtanP5 * (q11EdgeS002G011082F02AtanDown ^ 2)) = q11EdgeS002G011082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F02AtanDown ^ 2) 5 q11EdgeS002G011082F02AtanP5 q11EdgeS002G011082F02AtanP6 q11EdgeS002G011082F02AtanP5_exact hBridge19
def q11EdgeS002G011082F02AtanSeries : QI := ⟨((11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Rat) / (819 * 2 ^ 507)), ((11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS002G011082F02AtanShifted : QI := ⟨((11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Rat) / (819 * 2 ^ 507)), ((11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Rat) / (819 * 2 ^ 507))⟩
def q11EdgeS002G011082F02AtanPositive : QI := ⟨((50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361 : Rat) / (78105926513671875 * 2 ^ 507)), ((50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS002G011082F02AtanValue : QI := ⟨((845566300515 : Rat) / 549755813888), ((211391575129 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_9812e5b8ddbd1e06 : q11EdgeS002G011082F02AtanSeries.lo = N3.frac (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9561a1311056b0a5 : q11EdgeS002G011082F02AtanSeries.hi = N3.frac (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanSeries_exact : atser q11EdgeS002G011082F02AtanRatio = q11EdgeS002G011082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082F02AtanRatio q11EdgeS002G011082F02AtanDown q11EdgeS002G011082F02AtanUp q11EdgeS002G011082F02AtanH0 q11EdgeS002G011082F02AtanP6 q11EdgeS002G011082F02AtanSeries
    q11EdgeS002G011082F02AtanDown_exact q11EdgeS002G011082F02AtanUp_exact q11EdgeS002G011082F02AtanH0_exact q11EdgeS002G011082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F02AtanDown = N3.frac (17994534745) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G011082F02AtanUp = N3.frac (35989069491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082F02AtanH0 = N3.frac (158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587) (((63 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ac10b81d53754110
  have hBridge7 : q11EdgeS002G011082F02AtanP6 = N3.frac (1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_15637ebc6efa6310
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17994534745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17994534745 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (17994534745 : Int) * (158812189365604051239008132900268695483289816198554700114456216605255596117393726578992005152930220755093157404241337587 : Int) * (((63 * 2 ^ 429 : Nat) : Int) : Int) = (2857751459468881607933092146811462660709883164489556369992637866484517773940128511770701623801621895938043956622374759574545960315 : Int) * 549755813888 * ((63 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanH0) = N3.frac (2857751459468881607933092146811462660709883164489556369992637866484517773940128511770701623801621895938043956622374759574545960315) (((63 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17994534745 : Int) * (1152623493970722236913038811682316096095557707117671342813155951227292258039322805635435691592001311743452009846582275390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (20740923510159459304875798440350948893264272000881470781742140807463035929558099802277729355565371968253123717424406874017760009765625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanP6) = N3.frac (20740923510159459304875798440350948893264272000881470781742140807463035929558099802277729355565371968253123717424406874017760009765625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (20740923510159459304875798440350948893264272000881470781742140807463035929558099802277729355565371968253123717424406874017760009765625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (20740923510159459304875798440350948893264272000881470781742140807463035929558099802277729355565371968253123717424406874017760009765625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanP6) / (13 : Rat)) = N3.frac (20740923510159459304875798440350948893264272000881470781742140807463035929558099802277729355565371968253123717424406874017760009765625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((2857751459468881607933092146811462660709883164489556369992637866484517773940128511770701623801621895938043956622374759574545960315 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (20740923510159459304875798440350948893264272000881470781742140807463035929558099802277729355565371968253123717424406874017760009765625 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanH0) - ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanP6) / (13 : Rat))) = N3.frac (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((2857751459468881607933092146811462660709883164489556369992637866484517773940128511770701623801621895938043956622374759574545960315 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (20740923510159459304875798440350948893264272000881470781742140807463035929558099802277729355565371968253123717424406874017760009765625 : Int) * ((63 * 2 ^ 429 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (11228130957528291379089834920792439015617892589762607794258303600228878297018664768417582608592543007976971716697115476533051522634754623264338223729802055 : Int) * ((63 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanH0) + ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanP6) / (13 : Rat))) = N3.frac (11228130957528291379089834920792439015617892589762607794258303600228878297018664768417582608592543007976971716697115476533051522634754623264338223729802055) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35989069491 : Int) * 549755813888 - (17994534745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G011082F02AtanUp - q11EdgeS002G011082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((11228130957528291379089834920792439015617892589762607794258303600228878297018664768417582608592543007976971716697115476533051522634754623264338223729802055 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 507 : Nat) : Int)) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Int) * ((819 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanH0) + ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F02AtanUp - q11EdgeS002G011082F02AtanDown)) = N3.frac (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082F02AtanSeries.lo = N3.frac (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9812e5b8ddbd1e06
  have hBridge52 : q11EdgeS002G011082F02AtanSeries.hi = N3.frac (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9561a1311056b0a5
  have hInt53 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanH0) - ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanP6) / (13 : Rat))) = q11EdgeS002G011082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanH0) + ((q11EdgeS002G011082F02AtanDown * q11EdgeS002G011082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F02AtanUp - q11EdgeS002G011082F02AtanDown)) = q11EdgeS002G011082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_76c8502314e60473 : q11EdgeS002G011082F02AtanShifted.lo = N3.frac (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_623792957d2eeff7 : q11EdgeS002G011082F02AtanShifted.hi = N3.frac (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087) (((819 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanShifted_exact : atanS q11EdgeS002G011082F02AtanReduced = q11EdgeS002G011082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082F02AtanReduced q11EdgeS002G011082F02AtanRatio q11EdgeS002G011082F02AtanIndex q11EdgeS002G011082F02AtanSeries q11EdgeS002G011082F02AtanShifted
    q11EdgeS002G011082F02AtanIndex_exact q11EdgeS002G011082F02AtanRatio_exact q11EdgeS002G011082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F02AtanSeries.lo = N3.frac (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9812e5b8ddbd1e06
  have hBridge5 : q11EdgeS002G011082F02AtanSeries.hi = N3.frac (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9561a1311056b0a5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082F02AtanSeries.lo) = N3.frac (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 507 : Nat) : Int) + (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Int) * 1) * (((819 * 2 ^ 507 : Nat) : Int) : Int) = (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Int) * 1 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082F02AtanSeries.hi) = N3.frac (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087) (((819 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082F02AtanShifted.lo = N3.frac (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76c8502314e60473
  have hBridge17 : q11EdgeS002G011082F02AtanShifted.hi = N3.frac (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_623792957d2eeff7
  have hInt18 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082F02AtanSeries.lo) = q11EdgeS002G011082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Int) * ((819 * 2 ^ 507 : Nat) : Int) = (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Int) * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082F02AtanSeries.hi) = q11EdgeS002G011082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3dea609e674bb7d7 : q11EdgeS002G011082F02AtanPositive.lo = N3.frac (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7881a8f88e853123 : q11EdgeS002G011082F02AtanPositive.hi = N3.frac (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F02AtanPositive_exact : atanP q11EdgeS002G011082F02AtanMagnitude = q11EdgeS002G011082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082F02AtanMagnitude q11EdgeS002G011082F02AtanReduced q11EdgeS002G011082F02AtanShifted q11EdgeS002G011082F02AtanPositive
    q11EdgeS002G011082F02AtanReduced_exact q11EdgeS002G011082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F02AtanMagnitude = N3.frac (384219632216741490061) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (1 : Int) * 12576226293750000000 < (384219632216741490061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371643405922991490060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082F02AtanShifted.lo = N3.frac (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_76c8502314e60473
  have hBridge24 : q11EdgeS002G011082F02AtanShifted.hi = N3.frac (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087) (((819 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_623792957d2eeff7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (11228130957840390019557217444901512273821091223113206168140458308792556220594492338497341891170488649872601590278646025433006603707920137434423319636278087 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361 : Int) * 100000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F02AtanShifted.hi) = N3.frac (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 507 : Nat) : Int) - (11228130957528291376476478558512347143203541986278388233707005328117812978519155026677240081468222432889977817895878608533157934239279357138100462499333305 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327 : Int) * 200000000000000000000 * ((819 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F02AtanShifted.lo) = N3.frac (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082F02AtanPositive.lo = N3.frac (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3dea609e674bb7d7
  have hBridge46 : q11EdgeS002G011082F02AtanPositive.hi = N3.frac (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7881a8f88e853123
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F02AtanShifted.hi) = q11EdgeS002G011082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F02AtanShifted.lo) = q11EdgeS002G011082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082F02AtanValue_exact : atanI q11EdgeS002G011082F02AtanArgument = q11EdgeS002G011082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082F02AtanArgument q11EdgeS002G011082F02AtanMagnitude q11EdgeS002G011082F02AtanPositive q11EdgeS002G011082F02AtanValue
    q11EdgeS002G011082F02AtanMagnitude_exact q11EdgeS002G011082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F02AtanArgument = N3.frac (384219632216741490061) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (0 : Int) * 12576226293750000000 ≤ (384219632216741490061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384219632216741490061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F02AtanPositive.lo = N3.frac (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3dea609e674bb7d7
  have hBridge10 : q11EdgeS002G011082F02AtanPositive.hi = N3.frac (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7881a8f88e853123
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1691132601030 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 26665023247906205304212828155369542528118864754940067200889742076241140717139823868857381321902860647713799758837922100008850441690179821445022851646471431109205752283136 rfl
  have hInt13 : (50334948123148510012695577594060250802143294567735220570735300534261112846415642888713597053252963905611824122016085589055630133515308509414325272911473766185865744256361 : Int) * 1099511627776 < ((1691132601030 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6060891154766404455806731923998178488304839294245358367796972162903556295255543079987811617732338384348897925494007809128709776950935131077878321396728568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS002G011082F02AtanPositive.lo) = N3.frac (1691132601030) 1099511627776 := root129_rdn_cert (1691132601030 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1691132601032 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 26665023701849098474336809086490208510350919185601241244758732986745431750986680191534308270172875153109775745668545763494168034485661554941596652686411564562749170122751 rfl
  have hInt17 : (50334948123178274058868341352473947744778226394166873813424369144979713699585169877250562547449449466188285782780428215618898550284426119117056803513741610350030543090327 : Int) * 1099511627776 ≤ (1691132601032 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6060890700823511285682750992877512506072784863584184323927981252399265261408686757310884669462323878952921938663384145643392184155453397581304520356788435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS002G011082F02AtanPositive.hi) = N3.frac (1691132601032) 1099511627776 := root129_rup_cert (1691132601032 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082F02AtanValue.lo = N3.frac (845566300515) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G011082F02AtanValue.hi = N3.frac (211391575129) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1691132601030 : Int) * 549755813888 = (845566300515 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082F02AtanPositive.lo) = q11EdgeS002G011082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1691132601032 : Int) * 137438953472 = (211391575129 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082F02AtanPositive.hi) = q11EdgeS002G011082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082F02 : EV := ⟨⟨((3437562339805 : Rat) / 1099511627776), ((3437562339929 : Rat) / 1099511627776)⟩, ⟨((436646417581 : Rat) / 274877906944), ((1746585670349 : Rat) / 1099511627776)⟩, ⟨((845566300515 : Rat) / 549755813888), ((211391575129 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G011082F02AtU_exact : edge q11EdgeS002G011082F02U q11EdgeS002G011082Y = q11EdgeS002G011082F02 := by
  refine q11Edge082_exact q11EdgeS002G011082F02U q11EdgeS002G011082Y q11EdgeS002G011082F02LogArgument q11EdgeS002G011082F02AtanArgument q11EdgeS002G011082F02LogValue q11EdgeS002G011082F02AtanValue q11EdgeS002G011082F02
    q11EdgeS002G011082F02LogArgument_exact q11EdgeS002G011082F02AtanArgument_exact q11EdgeS002G011082F02LogValue_exact q11EdgeS002G011082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F02U = N3.frac (384219632216741490061) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (384219632216741490061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384219632216741490061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082F02LogValue.lo = N3.frac (436646417581) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G011082F02LogValue.hi = N3.frac (1746585670349) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (436646417581 : Int) * (274877906944 : Int) = (436646417581 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.lo) = N3.frac (436646417581) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1746585670349 : Int) * (1099511627776 : Int) = (1746585670349 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.hi) = N3.frac (1746585670349) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082F02AtanValue.lo = N3.frac (845566300515) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G011082F02AtanValue.hi = N3.frac (211391575129) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((436646417581 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (161768510637 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.lo) - (1 : Rat)) = N3.frac (161768510637) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (384219632216741490061 : Int) * (161768510637 : Int) * (21580952151571781319215022080000 : Int) = (62154637661198173624412108278857 : Int) * 78511046564278445000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.lo) - (1 : Rat))) = N3.frac (62154637661198173624412108278857) (21580952151571781319215022080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (845566300515 : Int) * (539523803789294532980375552 : Int) = (132925414270570714578515625 : Int) * 15702209312855689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082F02AtanValue.lo) = N3.frac (132925414270570714578515625) (539523803789294532980375552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((62154637661198173624412108278857 : Int) * 539523803789294532980375552 + (132925414270570714578515625 : Int) * 21580952151571781319215022080000) * (21580952151571781319215022080000 : Int) = (67471654232021002207552733278857 : Int) * 21580952151571781319215022080000 * 539523803789294532980375552 := rfl
  have hBridge57 : ((q11EdgeS002G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F02AtanValue.lo)) = N3.frac (67471654232021002207552733278857) (21580952151571781319215022080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1746585670349 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647074042573 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.hi) - (1 : Rat)) = N3.frac (647074042573) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (384219632216741490061 : Int) * (647074042573 : Int) * (86323808606287125276860088320000 : Int) = (248618550654398185303066970366953 : Int) * 78511046564278445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.hi) - (1 : Rat))) = N3.frac (248618550654398185303066970366953) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (211391575129 : Int) * (134880950947323633245093888 : Int) = (33231353567681979351796875 : Int) * 15702209312855689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082F02AtanValue.hi) = N3.frac (33231353567681979351796875) (134880950947323633245093888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((248618550654398185303066970366953 : Int) * 134880950947323633245093888 + (33231353567681979351796875 : Int) * 86323808606287125276860088320000) * (86323808606287125276860088320000 : Int) = (269886616937714652088216970366953 : Int) * 86323808606287125276860088320000 * 134880950947323633245093888 := rfl
  have hBridge77 : ((q11EdgeS002G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F02AtanValue.hi)) = N3.frac (269886616937714652088216970366953) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21580952151571781319215022080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3437562339805 : Int) * 21580952151571781319215022080000 ≤ (67471654232021002207552733278857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12009719352614261564487900332032 rfl
  have hInt80 : (67471654232021002207552733278857 : Int) * 1099511627776 < ((3437562339805 : Int)+1) * 21580952151571781319215022080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9571232798957519754727121747967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F02AtanValue.lo))) = N3.frac (3437562339805) 1099511627776 := root129_rdn_cert (3437562339805 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86323808606287125276860088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3437562339929 : Int)-1) * 86323808606287125276860088320000 < (269886616937714652088216970366953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19214663977318599663706626326527 rfl
  have hInt84 : (269886616937714652088216970366953 : Int) * 1099511627776 ≤ (3437562339929 : Int) * 86323808606287125276860088320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67109144628968525613153461993472 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F02AtanValue.hi))) = N3.frac (3437562339929) 1099511627776 := root129_rup_cert (3437562339929 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082F02.g.lo = N3.frac (3437562339805) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3437562339805 : Int) * 1099511627776 = (3437562339805 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F02AtanValue.lo))) = q11EdgeS002G011082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082F02.g.hi = N3.frac (3437562339929) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3437562339929 : Int) * 1099511627776 = (3437562339929 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F02AtanValue.hi))) = q11EdgeS002G011082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082F02.l.lo = N3.frac (436646417581) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (436646417581 : Int) * 274877906944 = (436646417581 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.lo) = q11EdgeS002G011082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082F02.l.hi = N3.frac (1746585670349) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1746585670349 : Int) * 1099511627776 = (1746585670349 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F02LogValue.hi) = q11EdgeS002G011082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082F02.a.lo = N3.frac (845566300515) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (845566300515 : Int) * 549755813888 = (845566300515 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G011082F02AtanValue.lo = q11EdgeS002G011082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082F02.a.hi = N3.frac (211391575129) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (211391575129 : Int) * 137438953472 = (211391575129 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G011082F02AtanValue.hi = q11EdgeS002G011082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082F02_exact : edge (q11EdgeS002G011082X + frequencyEdge 2) q11EdgeS002G011082Y = q11EdgeS002G011082F02 := by
  rw [q11EdgeS002G011082F02U_exact]
  exact q11EdgeS002G011082F02AtU_exact

end Li2Lean.P0.Q11Data
end
