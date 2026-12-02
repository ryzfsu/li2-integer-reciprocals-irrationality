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
def q11EdgeS002G011082E0U : Rat := ((187942015806045377561 : Rat) / 78511046564278445000)
def q11EdgeS002G011082E0LogArgument : Rat := ((35480362773031419391498464017455042308721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082E0AtanArgument : Rat := ((187942015806045377561 : Rat) / 12576226293750000000)
theorem q11EdgeS002G011082E0U_exact : q11EdgeS002G011082X = q11EdgeS002G011082E0U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082E0U = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187942015806045377561 : Int) * 78511046564278445000 = (187942015806045377561 : Int) * 78511046564278445000 := rfl
  have hBridge6 : q11EdgeS002G011082X = q11EdgeS002G011082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G011082E0LogArgument_exact : q11EdgeS002G011082E0U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082E0LogArgument := by
  have hBridge1 : q11EdgeS002G011082E0U = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187942015806045377561 : Int) * (187942015806045377561 : Int) * (6163984432618298222817103491618025000000 : Int) = (35322201305239810530209401517455042308721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082E0U * q11EdgeS002G011082E0U) = N3.frac (35322201305239810530209401517455042308721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0U ^ 2) = (q11EdgeS002G011082E0U * q11EdgeS002G011082E0U) := pow_two q11EdgeS002G011082E0U
  have hBridge8 : (q11EdgeS002G011082E0U ^ 2) = N3.frac (35322201305239810530209401517455042308721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((35322201305239810530209401517455042308721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (35480362773031419391498464017455042308721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082E0U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (35480362773031419391498464017455042308721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082E0LogArgument = N3.frac (35480362773031419391498464017455042308721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35480362773031419391498464017455042308721 : Int) * 6163984432618298222817103491618025000000 = (35480362773031419391498464017455042308721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082E0U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082E0AtanArgument_exact : q11EdgeS002G011082E0U / q11EdgeS002G011082Y = q11EdgeS002G011082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G011082E0U = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187942015806045377561 : Int) * 15702209312855689 * (12576226293750000000 : Int) = (187942015806045377561 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082E0U / q11EdgeS002G011082Y) = N3.frac (187942015806045377561) (12576226293750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082E0AtanArgument = N3.frac (187942015806045377561) (12576226293750000000) := rfl
  have hInt10 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187942015806045377561 : Int) * 12576226293750000000 = (187942015806045377561 : Int) * 12576226293750000000 := rfl
  have hBridge13 : (q11EdgeS002G011082E0U / q11EdgeS002G011082Y) = q11EdgeS002G011082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082E0LogK : Int := 3
def q11EdgeS002G011082E0LogDown : Rat := ((791109059673 : Rat) / 1099511627776)
def q11EdgeS002G011082E0LogUp : Rat := ((395554529837 : Rat) / 549755813888)
def q11EdgeS002G011082E0LogY : Rat := ((-308402568103 : Rat) / 1890620687449)
theorem q11EdgeS002G011082E0LogK_exact : logRed q11EdgeS002G011082E0LogArgument = q11EdgeS002G011082E0LogK := by
  have hBridge1 : q11EdgeS002G011082E0LogArgument = N3.frac (35480362773031419391498464017455042308721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2419096146462523346816558942663416241681 : Int) * 35480362773031419391498464017455042308721 + (-13924501237404030671670954505882719258526 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082E0LogArgument.num = (35480362773031419391498464017455042308721 : Int) ∧ q11EdgeS002G011082E0LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (2419096146462523346816558942663416241681) (-13924501237404030671670954505882719258526) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35480362773031419391498464017455042308721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35480362773031419391498464017455042308721 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35480362773031419391498464017455042308721 = 134 := N3.log2 hInt5 hInt6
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
  have hInt21 : (35480362773031419391498464017455042308721 : Int) * 1 * (24655937730473192891268413966472100000000 : Int) = (35480362773031419391498464017455042308721 : Int) * 6163984432618298222817103491618025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082E0LogArgument / pow2z (2 : Int)) = N3.frac (35480362773031419391498464017455042308721) (24655937730473192891268413966472100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24655937730473192891268413966472100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24655937730473192891268413966472099999999 rfl
  have hInt41 : (4 : Int) * 24655937730473192891268413966472100000000 < (35480362773031419391498464017455042308721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7817337397201486609421736186476726926162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G011082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G011082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35480362773031419391498464017455042308721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G011082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G011082E0LogDown_exact : rdn (q11EdgeS002G011082E0LogArgument / pow2z q11EdgeS002G011082E0LogK) = q11EdgeS002G011082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G011082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogArgument = N3.frac (35480362773031419391498464017455042308721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49311875460946385782536827932944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35480362773031419391498464017455042308721 : Int) * 1 * (49311875460946385782536827932944200000000 : Int) = (35480362773031419391498464017455042308721 : Int) * 6163984432618298222817103491618025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E0LogArgument / pow2z q11EdgeS002G011082E0LogK) = N3.frac (35480362773031419391498464017455042308721) (49311875460946385782536827932944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49311875460946385782536827932944200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791109059673 : Int) * 49311875460946385782536827932944200000000 ≤ (35480362773031419391498464017455042308721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37390478047601377112071685381529230634496 rfl
  have hInt18 : (35480362773031419391498464017455042308721 : Int) * 1099511627776 < ((791109059673 : Int)+1) * 49311875460946385782536827932944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11921397413345008670465142551414969365503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082E0LogArgument / pow2z q11EdgeS002G011082E0LogK)) = N3.frac (791109059673) 1099511627776 := root129_rdn_cert (791109059673 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082E0LogDown = N3.frac (791109059673) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791109059673 : Int) * 1099511627776 = (791109059673 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082E0LogArgument / pow2z q11EdgeS002G011082E0LogK)) = q11EdgeS002G011082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082E0LogUp_exact : rup (q11EdgeS002G011082E0LogArgument / pow2z q11EdgeS002G011082E0LogK) = q11EdgeS002G011082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G011082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogArgument = N3.frac (35480362773031419391498464017455042308721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49311875460946385782536827932944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35480362773031419391498464017455042308721 : Int) * 1 * (49311875460946385782536827932944200000000 : Int) = (35480362773031419391498464017455042308721 : Int) * 6163984432618298222817103491618025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E0LogArgument / pow2z q11EdgeS002G011082E0LogK) = N3.frac (35480362773031419391498464017455042308721) (49311875460946385782536827932944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49311875460946385782536827932944200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791109059674 : Int)-1) * 49311875460946385782536827932944200000000 < (35480362773031419391498464017455042308721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37390478047601377112071685381529230634495 rfl
  have hInt18 : (35480362773031419391498464017455042308721 : Int) * 1099511627776 ≤ (791109059674 : Int) * 49311875460946385782536827932944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11921397413345008670465142551414969365504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082E0LogArgument / pow2z q11EdgeS002G011082E0LogK)) = N3.frac (791109059674) 1099511627776 := root129_rup_cert (791109059674 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082E0LogUp = N3.frac (395554529837) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791109059674 : Int) * 549755813888 = (395554529837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082E0LogArgument / pow2z q11EdgeS002G011082E0LogK)) = q11EdgeS002G011082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082E0LogY_exact : logCoordinate q11EdgeS002G011082E0LogDown = q11EdgeS002G011082E0LogY := by
  have hBridge1 : q11EdgeS002G011082E0LogDown = N3.frac (791109059673) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((791109059673 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-308402568103 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082E0LogDown - (1 : Rat)) = N3.frac (-308402568103) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((791109059673 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1890620687449 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082E0LogDown + (1 : Rat)) = N3.frac (1890620687449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-308402568103 : Int) * 1099511627776 * (1890620687449 : Int) = (-308402568103 : Int) * 1099511627776 * (1890620687449 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082E0LogDown - (1 : Rat)) / (q11EdgeS002G011082E0LogDown + (1 : Rat))) = N3.frac (-308402568103) (1890620687449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082E0LogDown = ((q11EdgeS002G011082E0LogDown - (1 : Rat)) / (q11EdgeS002G011082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082E0LogDown = N3.frac (-308402568103) (1890620687449) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt23 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-308402568103 : Int) * 1890620687449 = (-308402568103 : Int) * 1890620687449 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082E0LogDown = q11EdgeS002G011082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082E0LogH0 : Rat := ((291438179358687398919033965045426942793216295916481012175836001276488732832236254863328604737431044334658500848032335560948724 : Rat) / 288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495)
def q11EdgeS002G011082E0LogH1 : Rat := ((27373512039069153562192249395074635377401228612306646926971619837252328408374584766591059435936530181 : Rat) / 80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495)
def q11EdgeS002G011082E0LogH2 : Rat := ((4609032676121049038465679546425316837150207282792066341048319552480437278624 : Rat) / 22606411729371858220265590307038853359953138036063804426967144732694533086495)
def q11EdgeS002G011082E0LogH3 : Rat := ((1291638030251635075630484456781284549972016943662095 : Rat) / 8854231187694749496784427682860006939344302592534293)
def q11EdgeS002G011082E0LogH4 : Rat := ((40174921718024152784571092 : Rat) / 353870211797202805266632499)
def q11EdgeS002G011082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082E0LogP1 : Rat := ((95112144012525553018609 : Rat) / 3574446583810129346127601)
def q11EdgeS002G011082E0LogP2 : Rat := ((9046319938659400404928037253813985031900294881 : Rat) / 12776668380511904035763964910331900345374174015201)
def q11EdgeS002G011082E0LogP3 : Rat := ((860414884789154218282151825380780667511872807278633145706226780440529 : Rat) / 45669518645195673172253717791997683555460884921341019044378070167059662801)
def q11EdgeS002G011082E0LogP4 : Rat := ((81835904432586617904886362622787698171671644906375892296139369542664127861050383494754804161 : Rat) / 163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401)
def q11EdgeS002G011082E0LogP5 : Rat := ((7783588327787456654438712980659208696533546854296822948347527276951419021086718888750142147552994291977118183632049 : Rat) / 583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001)
def q11EdgeS002G011082E0LogP6 : Rat := ((740313773966733526985461064443299438044235912560205515041005483392084040510138855904942271559073401757165954923300426878805154527305799841 : Rat) / 2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601)
theorem q11EdgeS002G011082E0LogH6_exact : hsum (q11EdgeS002G011082E0LogY ^ 2) 6 0 = q11EdgeS002G011082E0LogH6 := by
  have hBridge1 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt2 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge6 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge8 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082E0LogH5_exact : hsum (q11EdgeS002G011082E0LogY ^ 2) 5 1 = q11EdgeS002G011082E0LogH5 := by
  have hBridge1 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt2 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge6 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge8 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95112144012525553018609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3574446583810129346127601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH6)) = q11EdgeS002G011082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 5 0 q11EdgeS002G011082E0LogH6 q11EdgeS002G011082E0LogH5 q11EdgeS002G011082E0LogH6_exact hBridge32
theorem q11EdgeS002G011082E0LogH4_exact : hsum (q11EdgeS002G011082E0LogY ^ 2) 4 2 = q11EdgeS002G011082E0LogH4 := by
  have hBridge1 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt2 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge6 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge8 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogH4 = N3.frac (40174921718024152784571092) (353870211797202805266632499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39318912421911422807403611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95112144012525553018609 : Int) * (1 : Int) * (39318912421911422807403611 : Int) = (95112144012525553018609 : Int) * 3574446583810129346127601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH5) = N3.frac (95112144012525553018609) (39318912421911422807403611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39318912421911422807403611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353870211797202805266632499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39318912421911422807403611 + (95112144012525553018609 : Int) * 9) * (353870211797202805266632499 : Int) = (40174921718024152784571092 : Int) * 9 * 39318912421911422807403611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH5)) = N3.frac (40174921718024152784571092) (353870211797202805266632499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353870211797202805266632499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353870211797202805266632499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40174921718024152784571092 : Int) * 353870211797202805266632499 = (40174921718024152784571092 : Int) * 353870211797202805266632499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH5)) = q11EdgeS002G011082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 4 1 q11EdgeS002G011082E0LogH5 q11EdgeS002G011082E0LogH4 q11EdgeS002G011082E0LogH5_exact hBridge32
theorem q11EdgeS002G011082E0LogH3_exact : hsum (q11EdgeS002G011082E0LogY ^ 2) 3 3 = q11EdgeS002G011082E0LogH3 := by
  have hBridge1 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt2 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge6 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge8 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogH3 = N3.frac (1291638030251635075630484456781284549972016943662095) (8854231187694749496784427682860006939344302592534293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E0LogH4 = N3.frac (40174921718024152784571092) (353870211797202805266632499) := rfl
  have hInt19 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353870211797202805266632499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1264890169670678499540632526122858134192043227504899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95112144012525553018609 : Int) * (40174921718024152784571092 : Int) * (1264890169670678499540632526122858134192043227504899 : Int) = (3821122940136653727121704379775202254281959451028 : Int) * 3574446583810129346127601 * 353870211797202805266632499 := rfl
  have hBridge23 : ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH4) = N3.frac (3821122940136653727121704379775202254281959451028) (1264890169670678499540632526122858134192043227504899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1264890169670678499540632526122858134192043227504899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8854231187694749496784427682860006939344302592534293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1264890169670678499540632526122858134192043227504899 + (3821122940136653727121704379775202254281959451028 : Int) * 7) * (8854231187694749496784427682860006939344302592534293 : Int) = (1291638030251635075630484456781284549972016943662095 : Int) * 7 * 1264890169670678499540632526122858134192043227504899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH4)) = N3.frac (1291638030251635075630484456781284549972016943662095) (8854231187694749496784427682860006939344302592534293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8854231187694749496784427682860006939344302592534293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8854231187694749496784427682860006939344302592534293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1291638030251635075630484456781284549972016943662095 : Int) * 8854231187694749496784427682860006939344302592534293 = (1291638030251635075630484456781284549972016943662095 : Int) * 8854231187694749496784427682860006939344302592534293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH4)) = q11EdgeS002G011082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 3 2 q11EdgeS002G011082E0LogH4 q11EdgeS002G011082E0LogH3 q11EdgeS002G011082E0LogH4_exact hBridge32
theorem q11EdgeS002G011082E0LogH2_exact : hsum (q11EdgeS002G011082E0LogY ^ 2) 2 4 = q11EdgeS002G011082E0LogH2 := by
  have hBridge1 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt2 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge6 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge8 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogH2 = N3.frac (4609032676121049038465679546425316837150207282792066341048319552480437278624) (22606411729371858220265590307038853359953138036063804426967144732694533086495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E0LogH3 = N3.frac (1291638030251635075630484456781284549972016943662095) (8854231187694749496784427682860006939344302592534293) := rfl
  have hInt19 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8854231187694749496784427682860006939344302592534293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4521282345874371644053118061407770671990627607212760885393428946538906617299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95112144012525553018609 : Int) * (1291638030251635075630484456781284549972016943662095 : Int) * (4521282345874371644053118061407770671990627607212760885393428946538906617299 : Int) = (17550066049335478882512297003509233031915935115861091130978121188306132265 : Int) * 3574446583810129346127601 * 8854231187694749496784427682860006939344302592534293 := rfl
  have hBridge23 : ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH3) = N3.frac (17550066049335478882512297003509233031915935115861091130978121188306132265) (4521282345874371644053118061407770671990627607212760885393428946538906617299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4521282345874371644053118061407770671990627607212760885393428946538906617299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22606411729371858220265590307038853359953138036063804426967144732694533086495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4521282345874371644053118061407770671990627607212760885393428946538906617299 + (17550066049335478882512297003509233031915935115861091130978121188306132265 : Int) * 5) * (22606411729371858220265590307038853359953138036063804426967144732694533086495 : Int) = (4609032676121049038465679546425316837150207282792066341048319552480437278624 : Int) * 5 * 4521282345874371644053118061407770671990627607212760885393428946538906617299 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH3)) = N3.frac (4609032676121049038465679546425316837150207282792066341048319552480437278624) (22606411729371858220265590307038853359953138036063804426967144732694533086495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22606411729371858220265590307038853359953138036063804426967144732694533086495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22606411729371858220265590307038853359953138036063804426967144732694533086495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4609032676121049038465679546425316837150207282792066341048319552480437278624 : Int) * 22606411729371858220265590307038853359953138036063804426967144732694533086495 = (4609032676121049038465679546425316837150207282792066341048319552480437278624 : Int) * 22606411729371858220265590307038853359953138036063804426967144732694533086495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH3)) = q11EdgeS002G011082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 2 3 q11EdgeS002G011082E0LogH3 q11EdgeS002G011082E0LogH2 q11EdgeS002G011082E0LogH3_exact hBridge32
theorem q11EdgeS002G011082E0LogH1_exact : hsum (q11EdgeS002G011082E0LogY ^ 2) 1 5 = q11EdgeS002G011082E0LogH1 := by
  have hBridge1 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt2 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge6 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge8 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogH1 = N3.frac (27373512039069153562192249395074635377401228612306646926971619837252328408374584766591059435936530181) (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E0LogH2 = N3.frac (4609032676121049038465679546425316837150207282792066341048319552480437278624) (22606411729371858220265590307038853359953138036063804426967144732694533086495) := rfl
  have hInt19 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22606411729371858220265590307038853359953138036063804426967144732694533086495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95112144012525553018609 : Int) * (4609032676121049038465679546425316837150207282792066341048319552480437278624 : Int) * (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 : Int) = (438374979649661260726864775294296929657229161975713747191467102493329272283552187004689136389914016 : Int) * 3574446583810129346127601 * 22606411729371858220265590307038853359953138036063804426967144732694533086495 := rfl
  have hBridge23 : ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH2) = N3.frac (438374979649661260726864775294296929657229161975713747191467102493329272283552187004689136389914016) (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 + (438374979649661260726864775294296929657229161975713747191467102493329272283552187004689136389914016 : Int) * 3) * (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 : Int) = (27373512039069153562192249395074635377401228612306646926971619837252328408374584766591059435936530181 : Int) * 3 * 80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH2)) = N3.frac (27373512039069153562192249395074635377401228612306646926971619837252328408374584766591059435936530181) (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27373512039069153562192249395074635377401228612306646926971619837252328408374584766591059435936530181 : Int) * 80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 = (27373512039069153562192249395074635377401228612306646926971619837252328408374584766591059435936530181 : Int) * 80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH2)) = q11EdgeS002G011082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 1 4 q11EdgeS002G011082E0LogH2 q11EdgeS002G011082E0LogH1 q11EdgeS002G011082E0LogH2_exact hBridge32
theorem q11EdgeS002G011082E0LogH0_exact : hsum (q11EdgeS002G011082E0LogY ^ 2) 0 6 = q11EdgeS002G011082E0LogH0 := by
  have hBridge1 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt2 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge6 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge8 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E0LogH0 = N3.frac (291438179358687398919033965045426942793216295916481012175836001276488732832236254863328604737431044334658500848032335560948724) (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E0LogH1 = N3.frac (27373512039069153562192249395074635377401228612306646926971619837252328408374584766591059435936530181) (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495) := rfl
  have hInt19 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95112144012525553018609 : Int) * (27373512039069153562192249395074635377401228612306646926971619837252328408374584766591059435936530181 : Int) * (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 : Int) = (2603553419188547335916234619291667305388940854918887955661905011456484570343984599664145318881725625648084202461557983138229 : Int) * 3574446583810129346127601 * 80805411178258476904396153859341015343231998350992799539340458204276997408273097738759110898639848495 := rfl
  have hBridge23 : ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH1) = N3.frac (2603553419188547335916234619291667305388940854918887955661905011456484570343984599664145318881725625648084202461557983138229) (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 + (2603553419188547335916234619291667305388940854918887955661905011456484570343984599664145318881725625648084202461557983138229 : Int) * 1) * (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 : Int) = (291438179358687398919033965045426942793216295916481012175836001276488732832236254863328604737431044334658500848032335560948724 : Int) * 1 * 288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH1)) = N3.frac (291438179358687398919033965045426942793216295916481012175836001276488732832236254863328604737431044334658500848032335560948724) (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (291438179358687398919033965045426942793216295916481012175836001276488732832236254863328604737431044334658500848032335560948724 : Int) * 288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 = (291438179358687398919033965045426942793216295916481012175836001276488732832236254863328604737431044334658500848032335560948724 : Int) * 288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082E0LogY ^ 2) * q11EdgeS002G011082E0LogH1)) = q11EdgeS002G011082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 0 5 q11EdgeS002G011082E0LogH1 q11EdgeS002G011082E0LogH0 q11EdgeS002G011082E0LogH1_exact hBridge32
theorem q11EdgeS002G011082E0LogP0_exact : (q11EdgeS002G011082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082E0LogP0 := by
  have hBridge1 : q11EdgeS002G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082E0LogP1_exact : (q11EdgeS002G011082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082E0LogP1 := by
  have hBridge1 : q11EdgeS002G011082E0LogP1 = N3.frac (95112144012525553018609) (3574446583810129346127601) := rfl
  have hBridge2 : q11EdgeS002G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt4 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge8 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge10 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95112144012525553018609 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1 * 3574446583810129346127601 := rfl
  have hBridge15 : (q11EdgeS002G011082E0LogP0 * (q11EdgeS002G011082E0LogY ^ 2)) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95112144012525553018609 : Int) * 3574446583810129346127601 = (95112144012525553018609 : Int) * 3574446583810129346127601 := rfl
  have hBridge19 : (q11EdgeS002G011082E0LogP0 * (q11EdgeS002G011082E0LogY ^ 2)) = q11EdgeS002G011082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 0 q11EdgeS002G011082E0LogP0 q11EdgeS002G011082E0LogP1 q11EdgeS002G011082E0LogP0_exact hBridge19
theorem q11EdgeS002G011082E0LogP2_exact : (q11EdgeS002G011082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082E0LogP2 := by
  have hBridge1 : q11EdgeS002G011082E0LogP2 = N3.frac (9046319938659400404928037253813985031900294881) (12776668380511904035763964910331900345374174015201) := rfl
  have hBridge2 : q11EdgeS002G011082E0LogP1 = N3.frac (95112144012525553018609) (3574446583810129346127601) := rfl
  have hBridge3 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt4 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge8 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge10 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge9.trans hBridge8
  have hInt11 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12776668380511904035763964910331900345374174015201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95112144012525553018609 : Int) * (95112144012525553018609 : Int) * (12776668380511904035763964910331900345374174015201 : Int) = (9046319938659400404928037253813985031900294881 : Int) * 3574446583810129346127601 * 3574446583810129346127601 := rfl
  have hBridge15 : (q11EdgeS002G011082E0LogP1 * (q11EdgeS002G011082E0LogY ^ 2)) = N3.frac (9046319938659400404928037253813985031900294881) (12776668380511904035763964910331900345374174015201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12776668380511904035763964910331900345374174015201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12776668380511904035763964910331900345374174015201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9046319938659400404928037253813985031900294881 : Int) * 12776668380511904035763964910331900345374174015201 = (9046319938659400404928037253813985031900294881 : Int) * 12776668380511904035763964910331900345374174015201 := rfl
  have hBridge19 : (q11EdgeS002G011082E0LogP1 * (q11EdgeS002G011082E0LogY ^ 2)) = q11EdgeS002G011082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 1 q11EdgeS002G011082E0LogP1 q11EdgeS002G011082E0LogP2 q11EdgeS002G011082E0LogP1_exact hBridge19
theorem q11EdgeS002G011082E0LogP3_exact : (q11EdgeS002G011082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082E0LogP3 := by
  have hBridge1 : q11EdgeS002G011082E0LogP3 = N3.frac (860414884789154218282151825380780667511872807278633145706226780440529) (45669518645195673172253717791997683555460884921341019044378070167059662801) := rfl
  have hBridge2 : q11EdgeS002G011082E0LogP2 = N3.frac (9046319938659400404928037253813985031900294881) (12776668380511904035763964910331900345374174015201) := rfl
  have hBridge3 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt4 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge8 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge10 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge9.trans hBridge8
  have hInt11 : (12776668380511904035763964910331900345374174015201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45669518645195673172253717791997683555460884921341019044378070167059662801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9046319938659400404928037253813985031900294881 : Int) * (95112144012525553018609 : Int) * (45669518645195673172253717791997683555460884921341019044378070167059662801 : Int) = (860414884789154218282151825380780667511872807278633145706226780440529 : Int) * 12776668380511904035763964910331900345374174015201 * 3574446583810129346127601 := rfl
  have hBridge15 : (q11EdgeS002G011082E0LogP2 * (q11EdgeS002G011082E0LogY ^ 2)) = N3.frac (860414884789154218282151825380780667511872807278633145706226780440529) (45669518645195673172253717791997683555460884921341019044378070167059662801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45669518645195673172253717791997683555460884921341019044378070167059662801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45669518645195673172253717791997683555460884921341019044378070167059662801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (860414884789154218282151825380780667511872807278633145706226780440529 : Int) * 45669518645195673172253717791997683555460884921341019044378070167059662801 = (860414884789154218282151825380780667511872807278633145706226780440529 : Int) * 45669518645195673172253717791997683555460884921341019044378070167059662801 := rfl
  have hBridge19 : (q11EdgeS002G011082E0LogP2 * (q11EdgeS002G011082E0LogY ^ 2)) = q11EdgeS002G011082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 2 q11EdgeS002G011082E0LogP2 q11EdgeS002G011082E0LogP3 q11EdgeS002G011082E0LogP2_exact hBridge19
theorem q11EdgeS002G011082E0LogP4_exact : (q11EdgeS002G011082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082E0LogP4 := by
  have hBridge1 : q11EdgeS002G011082E0LogP4 = N3.frac (81835904432586617904886362622787698171671644906375892296139369542664127861050383494754804161) (163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401) := rfl
  have hBridge2 : q11EdgeS002G011082E0LogP3 = N3.frac (860414884789154218282151825380780667511872807278633145706226780440529) (45669518645195673172253717791997683555460884921341019044378070167059662801) := rfl
  have hBridge3 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt4 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge8 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge10 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge9.trans hBridge8
  have hInt11 : (45669518645195673172253717791997683555460884921341019044378070167059662801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (860414884789154218282151825380780667511872807278633145706226780440529 : Int) * (95112144012525553018609 : Int) * (163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401 : Int) = (81835904432586617904886362622787698171671644906375892296139369542664127861050383494754804161 : Int) * 45669518645195673172253717791997683555460884921341019044378070167059662801 * 3574446583810129346127601 := rfl
  have hBridge15 : (q11EdgeS002G011082E0LogP3 * (q11EdgeS002G011082E0LogY ^ 2)) = N3.frac (81835904432586617904886362622787698171671644906375892296139369542664127861050383494754804161) (163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81835904432586617904886362622787698171671644906375892296139369542664127861050383494754804161 : Int) * 163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401 = (81835904432586617904886362622787698171671644906375892296139369542664127861050383494754804161 : Int) * 163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401 := rfl
  have hBridge19 : (q11EdgeS002G011082E0LogP3 * (q11EdgeS002G011082E0LogY ^ 2)) = q11EdgeS002G011082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 3 q11EdgeS002G011082E0LogP3 q11EdgeS002G011082E0LogP4 q11EdgeS002G011082E0LogP3_exact hBridge19
theorem q11EdgeS002G011082E0LogP5_exact : (q11EdgeS002G011082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082E0LogP5 := by
  have hBridge1 : q11EdgeS002G011082E0LogP5 = N3.frac (7783588327787456654438712980659208696533546854296822948347527276951419021086718888750142147552994291977118183632049) (583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001) := rfl
  have hBridge2 : q11EdgeS002G011082E0LogP4 = N3.frac (81835904432586617904886362622787698171671644906375892296139369542664127861050383494754804161) (163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401) := rfl
  have hBridge3 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt4 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge8 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge10 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge9.trans hBridge8
  have hInt11 : (163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81835904432586617904886362622787698171671644906375892296139369542664127861050383494754804161 : Int) * (95112144012525553018609 : Int) * (583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001 : Int) = (7783588327787456654438712980659208696533546854296822948347527276951419021086718888750142147552994291977118183632049 : Int) * 163243254905572680614941724968365687562084845153520807150182743847024237188430500482341638179070401 * 3574446583810129346127601 := rfl
  have hBridge15 : (q11EdgeS002G011082E0LogP4 * (q11EdgeS002G011082E0LogY ^ 2)) = N3.frac (7783588327787456654438712980659208696533546854296822948347527276951419021086718888750142147552994291977118183632049) (583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7783588327787456654438712980659208696533546854296822948347527276951419021086718888750142147552994291977118183632049 : Int) * 583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001 = (7783588327787456654438712980659208696533546854296822948347527276951419021086718888750142147552994291977118183632049 : Int) * 583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001 := rfl
  have hBridge19 : (q11EdgeS002G011082E0LogP4 * (q11EdgeS002G011082E0LogY ^ 2)) = q11EdgeS002G011082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 4 q11EdgeS002G011082E0LogP4 q11EdgeS002G011082E0LogP5 q11EdgeS002G011082E0LogP4_exact hBridge19
theorem q11EdgeS002G011082E0LogP6_exact : (q11EdgeS002G011082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082E0LogP6 := by
  have hBridge1 : q11EdgeS002G011082E0LogP6 = N3.frac (740313773966733526985461064443299438044235912560205515041005483392084040510138855904942271559073401757165954923300426878805154527305799841) (2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601) := rfl
  have hBridge2 : q11EdgeS002G011082E0LogP5 = N3.frac (7783588327787456654438712980659208696533546854296822948347527276951419021086718888750142147552994291977118183632049) (583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001) := rfl
  have hBridge3 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hInt4 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge8 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge10 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge9.trans hBridge8
  have hInt11 : (583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7783588327787456654438712980659208696533546854296822948347527276951419021086718888750142147552994291977118183632049 : Int) * (95112144012525553018609 : Int) * (2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601 : Int) = (740313773966733526985461064443299438044235912560205515041005483392084040510138855904942271559073401757165954923300426878805154527305799841 : Int) * 583504294827270407238621677628556112096620919316287119636715345989964137902812667199322140239493573149515993223375308238001 * 3574446583810129346127601 := rfl
  have hBridge15 : (q11EdgeS002G011082E0LogP5 * (q11EdgeS002G011082E0LogY ^ 2)) = N3.frac (740313773966733526985461064443299438044235912560205515041005483392084040510138855904942271559073401757165954923300426878805154527305799841) (2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (740313773966733526985461064443299438044235912560205515041005483392084040510138855904942271559073401757165954923300426878805154527305799841 : Int) * 2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601 = (740313773966733526985461064443299438044235912560205515041005483392084040510138855904942271559073401757165954923300426878805154527305799841 : Int) * 2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601 := rfl
  have hBridge19 : (q11EdgeS002G011082E0LogP5 * (q11EdgeS002G011082E0LogY ^ 2)) = q11EdgeS002G011082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0LogY ^ 2) 5 q11EdgeS002G011082E0LogP5 q11EdgeS002G011082E0LogP6 q11EdgeS002G011082E0LogP5_exact hBridge19
def q11EdgeS002G011082E0LogPositive : QI := ⟨((7517292237 : Rat) / 4294967296), ((240553351617 : Rat) / 137438953472)⟩
theorem q11EdgeS002G011082E0LogPositive_exact : logPos q11EdgeS002G011082E0LogArgument q11EdgeS002G011082E0LogK = q11EdgeS002G011082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082E0LogArgument q11EdgeS002G011082E0LogK q11EdgeS002G011082E0LogDown q11EdgeS002G011082E0LogUp q11EdgeS002G011082E0LogY q11EdgeS002G011082E0LogH0 q11EdgeS002G011082E0LogP6 q11EdgeS002G011082E0LogPositive
    q11EdgeS002G011082E0LogDown_exact q11EdgeS002G011082E0LogUp_exact q11EdgeS002G011082E0LogY_exact q11EdgeS002G011082E0LogH0_exact q11EdgeS002G011082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E0LogDown = N3.frac (791109059673) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082E0LogUp = N3.frac (395554529837) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G011082E0LogY = N3.frac (-308402568103) (1890620687449) := rfl
  have hBridge7 : q11EdgeS002G011082E0LogH0 = N3.frac (291438179358687398919033965045426942793216295916481012175836001276488732832236254863328604737431044334658500848032335560948724) (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495) := rfl
  have hBridge8 : q11EdgeS002G011082E0LogP6 = N3.frac (740313773966733526985461064443299438044235912560205515041005483392084040510138855904942271559073401757165954923300426878805154527305799841) (2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (791109059673 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791109059672 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1890620687449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1890620687448 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-308402568103 : Int) * 1 < (0 : Int) * 1890620687449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308402568102 rfl
  have hBridge16 : q11EdgeS002G011082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082E0LogY) = N3.frac (308402568103) (1890620687449) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-308402568103) (1890620687449))
  have hInt18 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-308402568103 : Int) * (291438179358687398919033965045426942793216295916481012175836001276488732832236254863328604737431044334658500848032335560948724 : Int) * (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 : Int) = (-89880282957481919409815300987892404213495973747791936157664634594631511360005913664273364979803546083685930631033175621381637560700950572 : Int) * 1890620687449 * 288834625939498851583117730426135275487827355061562124220174096265032248261892270263664459418549318709010416645570777577810495 := rfl
  have hBridge22 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0) = N3.frac (-89880282957481919409815300987892404213495973747791936157664634594631511360005913664273364979803546083685930631033175621381637560700950572) (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-89880282957481919409815300987892404213495973747791936157664634594631511360005913664273364979803546083685930631033175621381637560700950572 : Int) * (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 : Int) = (-179760565914963838819630601975784808426991947495583872315329269189263022720011827328546729959607092167371861262066351242763275121401901144 : Int) * 1 * 546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) = N3.frac (-179760565914963838819630601975784808426991947495583872315329269189263022720011827328546729959607092167371861262066351242763275121401901144) (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3943276894780930878244679280178109724390945326811850729502399041405552404127721589497107051322002918241638454289637201169015603206940467801212709392613989241849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308402568103 : Int) * (740313773966733526985461064443299438044235912560205515041005483392084040510138855904942271559073401757165954923300426878805154527305799841 : Int) * (3943276894780930878244679280178109724390945326811850729502399041405552404127721589497107051322002918241638454289637201169015603206940467801212709392613989241849 : Int) = (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623 : Int) * 1890620687449 * 2085704933283875235202173210734752714980231969600640773667632747122683578607027408826058055694543900457589906284665197491939285827279075183823165601 := rfl
  have hBridge32 : ((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) = N3.frac (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623) (3943276894780930878244679280178109724390945326811850729502399041405552404127721589497107051322002918241638454289637201169015603206940467801212709392613989241849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1890620687449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-308402568103 : Int) * (-308402568103 : Int) * (3574446583810129346127601 : Int) = (95112144012525553018609 : Int) * 1890620687449 * 1890620687449 := rfl
  have hBridge37 : (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) = N3.frac (95112144012525553018609) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082E0LogY ^ 2) = (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogY) := pow_two q11EdgeS002G011082E0LogY
  have hBridge39 : (q11EdgeS002G011082E0LogY ^ 2) = N3.frac (95112144012525553018609) (3574446583810129346127601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3574446583810129346127601 - (95112144012525553018609 : Int) * 1) * (3574446583810129346127601 : Int) = (3479334439797603793108992 : Int) * 1 * 3574446583810129346127601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2)) = N3.frac (3479334439797603793108992) (3574446583810129346127601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3943276894780930878244679280178109724390945326811850729502399041405552404127721589497107051322002918241638454289637201169015603206940467801212709392613989241849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3574446583810129346127601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3838350576509338293545716117182790396032825040801669374653312796734073357282184472646632884276290163126925163411838111626651532706937552023263995301956742545408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3479334439797603793108992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623 : Int) * 3574446583810129346127601 * (3838350576509338293545716117182790396032825040801669374653312796734073357282184472646632884276290163126925163411838111626651532706937552023263995301956742545408 : Int) = (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623 : Int) * 3943276894780930878244679280178109724390945326811850729502399041405552404127721589497107051322002918241638454289637201169015603206940467801212709392613989241849 * (3479334439797603793108992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))) = N3.frac (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623) (3838350576509338293545716117182790396032825040801669374653312796734073357282184472646632884276290163126925163411838111626651532706937552023263995301956742545408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3838350576509338293545716117182790396032825040801669374653312796734073357282184472646632884276290163126925163411838111626651532706937552023263995301956742545408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623 : Int) * (1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704 : Int) = (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623 : Int) * 1 * 3838350576509338293545716117182790396032825040801669374653312796734073357282184472646632884276290163126925163411838111626651532706937552023263995301956742545408 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2)))) = N3.frac (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623) (1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G011082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G011082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G011082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((395554529837 : Int) * 1099511627776 - (791109059673 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G011082E0LogUp - q11EdgeS002G011082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791109059673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (791109059673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (791109059673 : Int) = (1 : Int) * 1099511627776 * (791109059673 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082E0LogUp - q11EdgeS002G011082E0LogDown) / q11EdgeS002G011082E0LogDown) = N3.frac (1) (791109059673) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-179760565914963838819630601975784808426991947495583872315329269189263022720011827328546729959607092167371861262066351242763275121401901144 : Int) * 1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704 - (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623 : Int) * 546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255) * (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) = (-104241188021912076912068473295948741917348361246163525050193451776731037354128765372019834250035308456183205988008615750717986914583068335897960329897075897065603 : Int) * 546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 * 1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) = N3.frac (-104241188021912076912068473295948741917348361246163525050193451776731037354128765372019834250035308456183205988008615750717986914583068335897960329897075897065603) (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-104241188021912076912068473295948741917348361246163525050193451776731037354128765372019834250035308456183205988008615750717986914583068335897960329897075897065603 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160) * (30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 : Int) = (52856724482044203056642449526515881781923385751325439700172271891194557101303664527683750700939554452669743503592264050304935380938475986952729530591174999537785384716561122541 : Int) * 316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) + ((q11EdgeS002G011082E0LogK : Rat) * L2.lo)) = N3.frac (52856724482044203056642449526515881781923385751325439700172271891194557101303664527683750700939554452669743503592264050304935380938475986952729530591174999537785384716561122541) (30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-179760565914963838819630601975784808426991947495583872315329269189263022720011827328546729959607092167371861262066351242763275121401901144 : Int) * 1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704 + (228314669093364485012587044217829526723459095149947134440109884429423633754527509370210462598780654772990253281506188042019678396374865708570889071623 : Int) * 546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255) * (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) = (-104241187946568236111258193241795017325464617427422023650710897411494775492418966233025756157865855798585589912921832167820944860716574465094254646068682503430013 : Int) * 546076719052810086262620065460960538259065152857917993008966282915057572509052799395468600751766675759939871108950936085145553145146977255 * 1919175288254669146772858058591395198016412520400834687326656398367036678641092236323316442138145081563462581705919055813325766353468776011631997650978371272704 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) = N3.frac (-104241187946568236111258193241795017325464617427422023650710897411494775492418966233025756157865855798585589912921832167820944860716574465094254646068682503430013) (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791109059673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-104241187946568236111258193241795017325464617427422023650710897411494775492418966233025756157865855798585589912921832167820944860716574465094254646068682503430013 : Int) * 791109059673 + (1 : Int) * 316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160) * (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) = (-104241187946167957643087304807892614415866203829287539749772998964199037155158276173098966963226361618605008556273456241491020675397442915712582333164408437940093 : Int) * 316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 * 791109059673 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) + ((q11EdgeS002G011082E0LogUp - q11EdgeS002G011082E0LogDown) / q11EdgeS002G011082E0LogDown)) = N3.frac (-104241187946167957643087304807892614415866203829287539749772998964199037155158276173098966963226361618605008556273456241491020675397442915712582333164408437940093) (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-104241187946167957643087304807892614415866203829287539749772998964199037155158276173098966963226361618605008556273456241491020675397442915712582333164408437940093 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160) * (30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 : Int) = (52856724489267725173296956234254966858172958710832306720153520461649193996406850573913356417905829428881123419839969636223445838657330447937243218781409613266429549644733643539 : Int) * 316663922562020409217521579667580207672708065866137723408898305730561051975780218993347212952793938457971325981476644209198751448322348041919279612411431259996160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) + ((q11EdgeS002G011082E0LogUp - q11EdgeS002G011082E0LogDown) / q11EdgeS002G011082E0LogDown)) + ((q11EdgeS002G011082E0LogK : Rat) * L2.hi)) = N3.frac (52856724489267725173296956234254966858172958710832306720153520461649193996406850573913356417905829428881123419839969636223445838657330447937243218781409613266429549644733643539) (30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1924426812672 : Int) * 30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 ≤ (52856724482044203056642449526515881781923385751325439700172271891194557101303664527683750700939554452669743503592264050304935380938475986952729530591174999537785384716561122541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3595886831743919470038869905435917637127143841177879150756109680856489924164420409841987111471485972911253682533655805368980168885756533949509641888960415848512230052715298816 rfl
  have hInt115 : (52856724482044203056642449526515881781923385751325439700172271891194557101303664527683750700939554452669743503592264050304935380938475986952729530591174999537785384716561122541 : Int) * 1099511627776 < ((1924426812672 : Int)+1) * 30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26603538156241730517899207989497802729609083753783070118433563335745172900063887218155145471459454508081189972621206046246806521666225205277716578471932000151487769947284701183 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) + ((q11EdgeS002G011082E0LogK : Rat) * L2.lo))) = N3.frac (1924426812672) 1099511627776 := root129_rdn_cert (1924426812672 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1924426812936 : Int)-1) * 30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 < (52856724489267725173296956234254966858172958710832306720153520461649193996406850573913356417905829428881123419839969636223445838657330447937243218781409613266429549644733643539 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3493675750251602274836512421984503117768377756001154051322939216549820325802883550860657390024148640567891175274246286153572716836287946987181375094397545507690913517235339263 rfl
  have hInt119 : (52856724489267725173296956234254966858172958710832306720153520461649193996406850573913356417905829428881123419839969636223445838657330447937243218781409613266429549644733643539 : Int) * 1099511627776 ≤ (1924426812936 : Int) * 30199424987985649987938077894933720366736227594960949269189673016601662824228307627997132582930940480992443655154861851615786690551981739227226220360892416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26705749237734047713101565472949217248967849838959795217866733800051842498425424077136475192906791840424552479880615565462213973715693792240044845266494870492309086482764660736 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) + ((q11EdgeS002G011082E0LogUp - q11EdgeS002G011082E0LogDown) / q11EdgeS002G011082E0LogDown)) + ((q11EdgeS002G011082E0LogK : Rat) * L2.hi))) = N3.frac (1924426812936) 1099511627776 := root129_rup_cert (1924426812936 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082E0LogPositive.lo = N3.frac (7517292237) (4294967296) := rfl
  have hBridge122 : q11EdgeS002G011082E0LogPositive.hi = N3.frac (240553351617) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1924426812672 : Int) * 4294967296 = (7517292237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) + ((q11EdgeS002G011082E0LogK : Rat) * L2.lo))) = q11EdgeS002G011082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1924426812936 : Int) * 137438953472 = (240553351617 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082E0LogY * q11EdgeS002G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E0LogY) * q11EdgeS002G011082E0LogP6) / ((1 : Rat) - (q11EdgeS002G011082E0LogY ^ 2))))) + ((q11EdgeS002G011082E0LogUp - q11EdgeS002G011082E0LogDown) / q11EdgeS002G011082E0LogDown)) + ((q11EdgeS002G011082E0LogK : Rat) * L2.hi))) = q11EdgeS002G011082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082E0LogValue : QI := ⟨((7517292237 : Rat) / 4294967296), ((240553351617 : Rat) / 137438953472)⟩
theorem q11EdgeS002G011082E0LogValue_exact : logI q11EdgeS002G011082E0LogArgument = q11EdgeS002G011082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082E0LogArgument q11EdgeS002G011082E0LogK q11EdgeS002G011082E0LogPositive q11EdgeS002G011082E0LogValue q11EdgeS002G011082E0LogK_exact q11EdgeS002G011082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E0LogArgument = N3.frac (35480362773031419391498464017455042308721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (35480362773031419391498464017455042308721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35480362773031419391498464017455042308720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082E0LogPositive.lo = N3.frac (7517292237) (4294967296) := rfl
  have hBridge10 : q11EdgeS002G011082E0LogPositive.hi = N3.frac (240553351617) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G011082E0LogValue.lo = N3.frac (7517292237) (4294967296) := rfl
  have hBridge12 : q11EdgeS002G011082E0LogValue.hi = N3.frac (240553351617) (137438953472) := rfl
  have hInt13 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7517292237 : Int) * 4294967296 = (7517292237 : Int) * 4294967296 := rfl
  have hBridge16 : q11EdgeS002G011082E0LogPositive.lo = q11EdgeS002G011082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (240553351617 : Int) * 137438953472 = (240553351617 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G011082E0LogPositive.hi = q11EdgeS002G011082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082E0AtanMagnitude : Rat := ((187942015806045377561 : Rat) / 12576226293750000000)
def q11EdgeS002G011082E0AtanReduced : Rat := ((12576226293750000000 : Rat) / 187942015806045377561)
def q11EdgeS002G011082E0AtanRatio : Rat := ((12576226293750000000 : Rat) / 187942015806045377561)
def q11EdgeS002G011082E0AtanDown : Rat := ((36787162743 : Rat) / 549755813888)
def q11EdgeS002G011082E0AtanUp : Rat := ((73574325487 : Rat) / 1099511627776)
def q11EdgeS002G011082E0AtanIndex : Nat := 0
theorem q11EdgeS002G011082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082E0AtanArgument = q11EdgeS002G011082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082E0AtanArgument = N3.frac (187942015806045377561) (12576226293750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (0 : Int) * 12576226293750000000 ≤ (187942015806045377561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187942015806045377561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082E0AtanMagnitude = N3.frac (187942015806045377561) (12576226293750000000) := rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187942015806045377561 : Int) * 12576226293750000000 = (187942015806045377561 : Int) * 12576226293750000000 := rfl
  have hBridge11 : q11EdgeS002G011082E0AtanArgument = q11EdgeS002G011082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082E0AtanMagnitude = q11EdgeS002G011082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G011082E0AtanMagnitude = N3.frac (187942015806045377561) (12576226293750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (1 : Int) * 12576226293750000000 < (187942015806045377561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175365789512295377560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12576226293750000000 * (187942015806045377561 : Int) = (12576226293750000000 : Int) * 1 * (187942015806045377561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082E0AtanMagnitude) = N3.frac (12576226293750000000) (187942015806045377561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082E0AtanReduced = N3.frac (12576226293750000000) (187942015806045377561) := rfl
  have hInt14 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12576226293750000000 : Int) * 187942015806045377561 = (12576226293750000000 : Int) * 187942015806045377561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082E0AtanMagnitude) = q11EdgeS002G011082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082E0AtanIndex_exact : atIdx q11EdgeS002G011082E0AtanReduced = q11EdgeS002G011082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G011082E0AtanReduced = N3.frac (12576226293750000000) (187942015806045377561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187942015806045377561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187942015806045377560 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12576226293750000000 : Int) * 8 < (1 : Int) * 187942015806045377561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87332205456045377560 rfl
  have hBridge13 : q11EdgeS002G011082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082E0AtanIndex]
theorem q11EdgeS002G011082E0AtanRatio_exact : (q11EdgeS002G011082E0AtanReduced - (q11EdgeS002G011082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082E0AtanReduced * ((q11EdgeS002G011082E0AtanIndex : Rat) / 4)) = q11EdgeS002G011082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G011082E0AtanReduced = N3.frac (12576226293750000000) (187942015806045377561) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12576226293750000000 : Int) * 1 - (0 : Int) * 187942015806045377561) * (187942015806045377561 : Int) = (12576226293750000000 : Int) * 187942015806045377561 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082E0AtanReduced - ((q11EdgeS002G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (12576226293750000000) (187942015806045377561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12576226293750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187942015806045377561 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082E0AtanReduced * ((q11EdgeS002G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082E0AtanReduced * ((q11EdgeS002G011082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12576226293750000000 : Int) * 1 * (187942015806045377561 : Int) = (12576226293750000000 : Int) * 187942015806045377561 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082E0AtanReduced - ((q11EdgeS002G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082E0AtanReduced * ((q11EdgeS002G011082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12576226293750000000) (187942015806045377561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082E0AtanRatio = N3.frac (12576226293750000000) (187942015806045377561) := rfl
  have hInt35 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187942015806045377561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12576226293750000000 : Int) * 187942015806045377561 = (12576226293750000000 : Int) * 187942015806045377561 := rfl
  have hBridge38 : ((q11EdgeS002G011082E0AtanReduced - ((q11EdgeS002G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082E0AtanReduced * ((q11EdgeS002G011082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082E0AtanDown_exact : rdn q11EdgeS002G011082E0AtanRatio = q11EdgeS002G011082E0AtanDown := by
  have hBridge1 : q11EdgeS002G011082E0AtanRatio = N3.frac (12576226293750000000) (187942015806045377561) := rfl
  have hInt2 : 0 < (187942015806045377561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73574325486 : Int) * 187942015806045377561 ≤ (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111454780041225180354 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 < ((73574325486 : Int)+1) * 187942015806045377561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76487235764820197206 rfl
  have hBridge5 : (rdn q11EdgeS002G011082E0AtanRatio) = N3.frac (73574325486) 1099511627776 := root129_rdn_cert (73574325486 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73574325486 : Int) * 549755813888 = (36787162743 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082E0AtanRatio) = q11EdgeS002G011082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082E0AtanUp_exact : rup q11EdgeS002G011082E0AtanRatio = q11EdgeS002G011082E0AtanUp := by
  have hBridge1 : q11EdgeS002G011082E0AtanRatio = N3.frac (12576226293750000000) (187942015806045377561) := rfl
  have hInt2 : 0 < (187942015806045377561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73574325487 : Int)-1) * 187942015806045377561 < (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111454780041225180353 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 ≤ (73574325487 : Int) * 187942015806045377561 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76487235764820197207 rfl
  have hBridge5 : (rup q11EdgeS002G011082E0AtanRatio) = N3.frac (73574325487) 1099511627776 := root129_rup_cert (73574325487 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082E0AtanUp = N3.frac (73574325487) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73574325487 : Int) * 1099511627776 = (73574325487 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082E0AtanRatio) = q11EdgeS002G011082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082E0AtanH0 : Rat := ((969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G011082E0AtanH1 : Rat := ((3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G011082E0AtanH2 : Rat := ((2118962629412394189813307419381287154579693150871152181262637663442574093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G011082E0AtanH3 : Rat := ((1001295901260142583724508534322357326291002264935 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G011082E0AtanH4 : Rat := ((3312366345856110524885543 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G011082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082E0AtanP1 : Rat := ((1353295342679967284049 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G011082E0AtanP2 : Rat := ((1831408284519290080894160706892973449834401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G011082E0AtanP3 : Rat := ((2478436301985463692830290807492876223479914654665905596778769649 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G011082E0AtanP4 : Rat := ((3354056304605888968166854279777238925667701677311874141567928744603363479334323028801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G011082E0AtanP5 : Rat := ((4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G011082E0AtanP6 : Rat := ((6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G011082E0AtanH6_exact : hsum (-q11EdgeS002G011082E0AtanDown ^ 2) 6 0 = q11EdgeS002G011082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge8 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (-1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082E0AtanH5_exact : hsum (-q11EdgeS002G011082E0AtanDown ^ 2) 5 1 = q11EdgeS002G011082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge8 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (-1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1353295342679967284049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH6)) = q11EdgeS002G011082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E0AtanDown ^ 2) 5 0 q11EdgeS002G011082E0AtanH6 q11EdgeS002G011082E0AtanH5 q11EdgeS002G011082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ab651fe1af16efa1 : q11EdgeS002G011082E0AtanH4 = N3.frac (3312366345856110524885543) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanH4_exact : hsum (-q11EdgeS002G011082E0AtanDown ^ 2) 4 2 = q11EdgeS002G011082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge8 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (-1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E0AtanH4 = N3.frac (3312366345856110524885543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ab651fe1af16efa1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1353295342679967284049 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1353295342679967284049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH5) = N3.frac (-1353295342679967284049) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1353295342679967284049 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3312366345856110524885543 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH5)) = N3.frac (3312366345856110524885543) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3312366345856110524885543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3312366345856110524885543 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH5)) = q11EdgeS002G011082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E0AtanDown ^ 2) 4 1 q11EdgeS002G011082E0AtanH5 q11EdgeS002G011082E0AtanH4 q11EdgeS002G011082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f8a2348433229cf : q11EdgeS002G011082E0AtanH3 = N3.frac (1001295901260142583724508534322357326291002264935) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanH3_exact : hsum (-q11EdgeS002G011082E0AtanDown ^ 2) 3 3 = q11EdgeS002G011082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge8 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (-1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E0AtanH3 = N3.frac (1001295901260142583724508534322357326291002264935) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f8a2348433229cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E0AtanH4 = N3.frac (3312366345856110524885543) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ab651fe1af16efa1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1353295342679967284049 : Int) * (3312366345856110524885543 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-498067772121881791503541167155321388921622623 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH4) = N3.frac (-498067772121881791503541167155321388921622623) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-498067772121881791503541167155321388921622623 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001295901260142583724508534322357326291002264935 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH4)) = N3.frac (1001295901260142583724508534322357326291002264935) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001295901260142583724508534322357326291002264935 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001295901260142583724508534322357326291002264935 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH4)) = q11EdgeS002G011082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E0AtanDown ^ 2) 3 2 q11EdgeS002G011082E0AtanH4 q11EdgeS002G011082E0AtanH3 q11EdgeS002G011082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d67ca90ec9ce981e : q11EdgeS002G011082E0AtanH2 = N3.frac (2118962629412394189813307419381287154579693150871152181262637663442574093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanH2_exact : hsum (-q11EdgeS002G011082E0AtanDown ^ 2) 2 4 = q11EdgeS002G011082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge8 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (-1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E0AtanH2 = N3.frac (2118962629412394189813307419381287154579693150871152181262637663442574093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d67ca90ec9ce981e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E0AtanH3 = N3.frac (1001295901260142583724508534322357326291002264935) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6f8a2348433229cf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1353295342679967284049 : Int) * (1001295901260142583724508534322357326291002264935 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1355049079819891343319477240007336955049682511465375545483959497521815 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH3) = N3.frac (-1355049079819891343319477240007336955049682511465375545483959497521815) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1355049079819891343319477240007336955049682511465375545483959497521815 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2118962629412394189813307419381287154579693150871152181262637663442574093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH3)) = N3.frac (2118962629412394189813307419381287154579693150871152181262637663442574093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2118962629412394189813307419381287154579693150871152181262637663442574093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2118962629412394189813307419381287154579693150871152181262637663442574093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH3)) = q11EdgeS002G011082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E0AtanDown ^ 2) 2 3 q11EdgeS002G011082E0AtanH3 q11EdgeS002G011082E0AtanH2 q11EdgeS002G011082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb4f085d6466c8c4 : q11EdgeS002G011082E0AtanH1 = N3.frac (3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanH1_exact : hsum (-q11EdgeS002G011082E0AtanDown ^ 2) 1 5 = q11EdgeS002G011082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge8 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (-1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E0AtanH1 = N3.frac (3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb4f085d6466c8c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E0AtanH2 = N3.frac (2118962629412394189813307419381287154579693150871152181262637663442574093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d67ca90ec9ce981e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1353295342679967284049 : Int) * (2118962629412394189813307419381287154579693150871152181262637663442574093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2867582257696690518265086142288678856571727559336558673001531775607117084115797247494659542557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH2) = N3.frac (-2867582257696690518265086142288678856571727559336558673001531775607117084115797247494659542557) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2867582257696690518265086142288678856571727559336558673001531775607117084115797247494659542557 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH2)) = N3.frac (3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH2)) = q11EdgeS002G011082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E0AtanDown ^ 2) 1 4 q11EdgeS002G011082E0AtanH2 q11EdgeS002G011082E0AtanH1 q11EdgeS002G011082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_367f7bfc96c6d458 : q11EdgeS002G011082E0AtanH0 = N3.frac (969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanH0_exact : hsum (-q11EdgeS002G011082E0AtanDown ^ 2) 0 6 = q11EdgeS002G011082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge8 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (-1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E0AtanH0 = N3.frac (969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_367f7bfc96c6d458
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E0AtanH1 = N3.frac (3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fb4f085d6466c8c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1353295342679967284049 : Int) * (3203721506467341107047092854367186948282008415397425153784163447687063783222444060440486347429289 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1445193797981967135631307618511287719092802696256564809386163813962645955254368049466290941062733194111331951468370387 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH1) = N3.frac (-1445193797981967135631307618511287719092802696256564809386163813962645955254368049466290941062733194111331951468370387) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1445193797981967135631307618511287719092802696256564809386163813962645955254368049466290941062733194111331951468370387 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH1)) = N3.frac (969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082E0AtanDown ^ 2)) * q11EdgeS002G011082E0AtanH1)) = q11EdgeS002G011082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E0AtanDown ^ 2) 0 5 q11EdgeS002G011082E0AtanH1 q11EdgeS002G011082E0AtanH0 q11EdgeS002G011082E0AtanH1_exact hBridge33
theorem q11EdgeS002G011082E0AtanP0_exact : (q11EdgeS002G011082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_36c72e3fa836c361 : q11EdgeS002G011082E0AtanP1 = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanP1_exact : (q11EdgeS002G011082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G011082E0AtanP1 = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36c72e3fa836c361
  have hBridge2 : q11EdgeS002G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge10 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1353295342679967284049 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E0AtanP0 * (q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1353295342679967284049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1353295342679967284049 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E0AtanP0 * (q11EdgeS002G011082E0AtanDown ^ 2)) = q11EdgeS002G011082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0AtanDown ^ 2) 0 q11EdgeS002G011082E0AtanP0 q11EdgeS002G011082E0AtanP1 q11EdgeS002G011082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fcfb16859c117936 : q11EdgeS002G011082E0AtanP2 = N3.frac (1831408284519290080894160706892973449834401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanP2_exact : (q11EdgeS002G011082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G011082E0AtanP2 = N3.frac (1831408284519290080894160706892973449834401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fcfb16859c117936
  have hBridge2 : q11EdgeS002G011082E0AtanP1 = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_36c72e3fa836c361
  have hBridge3 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge10 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1353295342679967284049 : Int) * (1353295342679967284049 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1831408284519290080894160706892973449834401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E0AtanP1 * (q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (1831408284519290080894160706892973449834401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1831408284519290080894160706892973449834401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1831408284519290080894160706892973449834401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E0AtanP1 * (q11EdgeS002G011082E0AtanDown ^ 2)) = q11EdgeS002G011082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0AtanDown ^ 2) 1 q11EdgeS002G011082E0AtanP1 q11EdgeS002G011082E0AtanP2 q11EdgeS002G011082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9cf80369697cb8f2 : q11EdgeS002G011082E0AtanP3 = N3.frac (2478436301985463692830290807492876223479914654665905596778769649) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanP3_exact : (q11EdgeS002G011082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G011082E0AtanP3 = N3.frac (2478436301985463692830290807492876223479914654665905596778769649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9cf80369697cb8f2
  have hBridge2 : q11EdgeS002G011082E0AtanP2 = N3.frac (1831408284519290080894160706892973449834401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fcfb16859c117936
  have hBridge3 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge10 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1831408284519290080894160706892973449834401 : Int) * (1353295342679967284049 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2478436301985463692830290807492876223479914654665905596778769649 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E0AtanP2 * (q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (2478436301985463692830290807492876223479914654665905596778769649) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2478436301985463692830290807492876223479914654665905596778769649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2478436301985463692830290807492876223479914654665905596778769649 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E0AtanP2 * (q11EdgeS002G011082E0AtanDown ^ 2)) = q11EdgeS002G011082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0AtanDown ^ 2) 2 q11EdgeS002G011082E0AtanP2 q11EdgeS002G011082E0AtanP3 q11EdgeS002G011082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_163c8b124df5cbb4 : q11EdgeS002G011082E0AtanP4 = N3.frac (3354056304605888968166854279777238925667701677311874141567928744603363479334323028801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanP4_exact : (q11EdgeS002G011082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G011082E0AtanP4 = N3.frac (3354056304605888968166854279777238925667701677311874141567928744603363479334323028801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_163c8b124df5cbb4
  have hBridge2 : q11EdgeS002G011082E0AtanP3 = N3.frac (2478436301985463692830290807492876223479914654665905596778769649) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9cf80369697cb8f2
  have hBridge3 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge10 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2478436301985463692830290807492876223479914654665905596778769649 : Int) * (1353295342679967284049 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3354056304605888968166854279777238925667701677311874141567928744603363479334323028801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E0AtanP3 * (q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (3354056304605888968166854279777238925667701677311874141567928744603363479334323028801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3354056304605888968166854279777238925667701677311874141567928744603363479334323028801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3354056304605888968166854279777238925667701677311874141567928744603363479334323028801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E0AtanP3 * (q11EdgeS002G011082E0AtanDown ^ 2)) = q11EdgeS002G011082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0AtanDown ^ 2) 3 q11EdgeS002G011082E0AtanP3 q11EdgeS002G011082E0AtanP4 q11EdgeS002G011082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab0846e62f05db1c : q11EdgeS002G011082E0AtanP5 = N3.frac (4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanP5_exact : (q11EdgeS002G011082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G011082E0AtanP5 = N3.frac (4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab0846e62f05db1c
  have hBridge2 : q11EdgeS002G011082E0AtanP4 = N3.frac (3354056304605888968166854279777238925667701677311874141567928744603363479334323028801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_163c8b124df5cbb4
  have hBridge3 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge10 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3354056304605888968166854279777238925667701677311874141567928744603363479334323028801 : Int) * (1353295342679967284049 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E0AtanP4 * (q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E0AtanP4 * (q11EdgeS002G011082E0AtanDown ^ 2)) = q11EdgeS002G011082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0AtanDown ^ 2) 4 q11EdgeS002G011082E0AtanP4 q11EdgeS002G011082E0AtanP5 q11EdgeS002G011082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_11aa54e06db069f7 : q11EdgeS002G011082E0AtanP6 = N3.frac (6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanP6_exact : (q11EdgeS002G011082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G011082E0AtanP6 = N3.frac (6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_11aa54e06db069f7
  have hBridge2 : q11EdgeS002G011082E0AtanP5 = N3.frac (4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ab0846e62f05db1c
  have hBridge3 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36787162743 : Int) * (36787162743 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1353295342679967284049 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E0AtanDown ^ 2) = (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanDown) := pow_two q11EdgeS002G011082E0AtanDown
  have hBridge10 : (q11EdgeS002G011082E0AtanDown ^ 2) = N3.frac (1353295342679967284049) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4539028776109531242379681946630969158611266056766176060475843409839697277026359846393039713301851574895249 : Int) * (1353295342679967284049 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E0AtanP5 * (q11EdgeS002G011082E0AtanDown ^ 2)) = N3.frac (6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E0AtanP5 * (q11EdgeS002G011082E0AtanDown ^ 2)) = q11EdgeS002G011082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E0AtanDown ^ 2) 5 q11EdgeS002G011082E0AtanP5 q11EdgeS002G011082E0AtanP6 q11EdgeS002G011082E0AtanP5_exact hBridge19
def q11EdgeS002G011082E0AtanSeries : QI := ⟨((140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Rat) / (5005 * 2 ^ 507)), ((140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G011082E0AtanShifted : QI := ⟨((140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Rat) / (5005 * 2 ^ 507)), ((140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G011082E0AtanPositive : QI := ⟨((60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469 : Rat) / (95462799072265625 * 2 ^ 507)), ((60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G011082E0AtanValue : QI := ⟨((1653644020667 : Rat) / 1099511627776), ((1653644020669 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ee5bb3172a03169f : q11EdgeS002G011082E0AtanSeries.lo = N3.frac (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d20613eeef73a970 : q11EdgeS002G011082E0AtanSeries.hi = N3.frac (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanSeries_exact : atser q11EdgeS002G011082E0AtanRatio = q11EdgeS002G011082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082E0AtanRatio q11EdgeS002G011082E0AtanDown q11EdgeS002G011082E0AtanUp q11EdgeS002G011082E0AtanH0 q11EdgeS002G011082E0AtanP6 q11EdgeS002G011082E0AtanSeries
    q11EdgeS002G011082E0AtanDown_exact q11EdgeS002G011082E0AtanUp_exact q11EdgeS002G011082E0AtanH0_exact q11EdgeS002G011082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E0AtanDown = N3.frac (36787162743) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G011082E0AtanUp = N3.frac (73574325487) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082E0AtanH0 = N3.frac (969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_367f7bfc96c6d458
  have hBridge7 : q11EdgeS002G011082E0AtanP6 = N3.frac (6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_11aa54e06db069f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (36787162743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36787162743 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (36787162743 : Int) * (969420238881178000654924240449027356438071972928012041088859785666651938494436901415781229579301588195363981729691575853 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (35662220094079831349644058617734032757346422469249869178999487859627223609331276692526991201018412949221222474010642636100440044779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanH0) = N3.frac (35662220094079831349644058617734032757346422469249869178999487859627223609331276692526991201018412949221222474010642636100440044779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36787162743 : Int) * (6142646502999380581227351029240608216205383007797958926986507785746580909651170551263490812965235219112362243134593774203583201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (225970536578558051069804492995462806153850354620510353110282316479496047679154590429779060810837482406761733841360835624821810428927880343 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanP6) = N3.frac (225970536578558051069804492995462806153850354620510353110282316479496047679154590429779060810837482406761733841360835624821810428927880343) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (225970536578558051069804492995462806153850354620510353110282316479496047679154590429779060810837482406761733841360835624821810428927880343 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (225970536578558051069804492995462806153850354620510353110282316479496047679154590429779060810837482406761733841360835624821810428927880343 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanP6) / (13 : Rat)) = N3.frac (225970536578558051069804492995462806153850354620510353110282316479496047679154590429779060810837482406761733841360835624821810428927880343) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((35662220094079831349644058617734032757346422469249869178999487859627223609331276692526991201018412949221222474010642636100440044779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (225970536578558051069804492995462806153850354620510353110282316479496047679154590429779060810837482406761733841360835624821810428927880343 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanH0) - ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanP6) / (13 : Rat))) = N3.frac (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((35662220094079831349644058617734032757346422469249869178999487859627223609331276692526991201018412949221222474010642636100440044779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (225970536578558051069804492995462806153850354620510353110282316479496047679154590429779060810837482406761733841360835624821810428927880343 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140117180633666550727341571395721906927133324809108143343588525507557146260202696073371230053400926346949951351506573044577762323393216380487453564959461143 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanH0) + ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanP6) / (13 : Rat))) = N3.frac (140117180633666550727341571395721906927133324809108143343588525507557146260202696073371230053400926346949951351506573044577762323393216380487453564959461143) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73574325487 : Int) * 549755813888 - (36787162743 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G011082E0AtanUp - q11EdgeS002G011082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((140117180633666550727341571395721906927133324809108143343588525507557146260202696073371230053400926346949951351506573044577762323393216380487453564959461143 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanH0) + ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G011082E0AtanUp - q11EdgeS002G011082E0AtanDown)) = N3.frac (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082E0AtanSeries.lo = N3.frac (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee5bb3172a03169f
  have hBridge52 : q11EdgeS002G011082E0AtanSeries.hi = N3.frac (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d20613eeef73a970
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanH0) - ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanP6) / (13 : Rat))) = q11EdgeS002G011082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanH0) + ((q11EdgeS002G011082E0AtanDown * q11EdgeS002G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G011082E0AtanUp - q11EdgeS002G011082E0AtanDown)) = q11EdgeS002G011082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9e37d43a3c7e2aaa : q11EdgeS002G011082E0AtanShifted.lo = N3.frac (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fba8720ab30aece : q11EdgeS002G011082E0AtanShifted.hi = N3.frac (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanShifted_exact : atanS q11EdgeS002G011082E0AtanReduced = q11EdgeS002G011082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082E0AtanReduced q11EdgeS002G011082E0AtanRatio q11EdgeS002G011082E0AtanIndex q11EdgeS002G011082E0AtanSeries q11EdgeS002G011082E0AtanShifted
    q11EdgeS002G011082E0AtanIndex_exact q11EdgeS002G011082E0AtanRatio_exact q11EdgeS002G011082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E0AtanSeries.lo = N3.frac (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee5bb3172a03169f
  have hBridge5 : q11EdgeS002G011082E0AtanSeries.hi = N3.frac (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d20613eeef73a970
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082E0AtanSeries.lo) = N3.frac (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082E0AtanSeries.hi) = N3.frac (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082E0AtanShifted.lo = N3.frac (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e37d43a3c7e2aaa
  have hBridge17 : q11EdgeS002G011082E0AtanShifted.hi = N3.frac (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fba8720ab30aece
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082E0AtanSeries.lo) = q11EdgeS002G011082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082E0AtanSeries.hi) = q11EdgeS002G011082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8a2f788d06d59cc0 : q11EdgeS002G011082E0AtanPositive.lo = N3.frac (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b37c416ec5a98951 : q11EdgeS002G011082E0AtanPositive.hi = N3.frac (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E0AtanPositive_exact : atanP q11EdgeS002G011082E0AtanMagnitude = q11EdgeS002G011082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082E0AtanMagnitude q11EdgeS002G011082E0AtanReduced q11EdgeS002G011082E0AtanShifted q11EdgeS002G011082E0AtanPositive
    q11EdgeS002G011082E0AtanReduced_exact q11EdgeS002G011082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E0AtanMagnitude = N3.frac (187942015806045377561) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (1 : Int) * 12576226293750000000 < (187942015806045377561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175365789512295377560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082E0AtanShifted.lo = N3.frac (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9e37d43a3c7e2aaa
  have hBridge24 : q11EdgeS002G011082E0AtanShifted.hi = N3.frac (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1fba8720ab30aece
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (140117180635573820196864464598610687949486205346250688961757248726557400237610531223858647891377260825201022801171481954521932263284783411526862484387925783 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082E0AtanShifted.hi) = N3.frac (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (140117180633666376730028405906022583177673718302747404878815467714585251342819006861414517104366295417073127006645119838042704475549785267693423290491597033 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082E0AtanShifted.lo) = N3.frac (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082E0AtanPositive.lo = N3.frac (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a2f788d06d59cc0
  have hBridge46 : q11EdgeS002G011082E0AtanPositive.hi = N3.frac (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b37c416ec5a98951
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082E0AtanShifted.hi) = q11EdgeS002G011082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082E0AtanShifted.lo) = q11EdgeS002G011082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082E0AtanValue_exact : atanI q11EdgeS002G011082E0AtanArgument = q11EdgeS002G011082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082E0AtanArgument q11EdgeS002G011082E0AtanMagnitude q11EdgeS002G011082E0AtanPositive q11EdgeS002G011082E0AtanValue
    q11EdgeS002G011082E0AtanMagnitude_exact q11EdgeS002G011082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E0AtanArgument = N3.frac (187942015806045377561) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (0 : Int) * 12576226293750000000 ≤ (187942015806045377561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187942015806045377561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082E0AtanPositive.lo = N3.frac (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a2f788d06d59cc0
  have hBridge10 : q11EdgeS002G011082E0AtanPositive.hi = N3.frac (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b37c416ec5a98951
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1653644020667 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32602978712904679954500896589448473343591835056454219446117289240114760778354343208836632249016987915425426051054803312963365831874666647722801464981171749133473697234944 rfl
  have hInt13 : (60156722146583709056840726348623093145845833150474992950101526344303413720062941094132079616193687571369037908059668272345640405906876524644112196547478138513905625358469 : Int) * 1099511627776 < ((1653644020667 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7395361112584065307745232396445407898703803225883522915610917052173202236795549728640825788314922012651204452017555464871429990908918294249633302071628250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G011082E0AtanPositive.lo) = N3.frac (1653644020667) 1099511627776 := root129_rdn_cert (1653644020667 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1653644020669 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32606627920930874934343748978015846780041376520786247946773601811648600285320107204369094149137237609842001506001655116660753127102019948938026539732743023354471207927807 rfl
  have hInt17 : (60156722146620090653927086965074376150794234339904875947372532524377290940759665094542725417044640081102809929434651074024583048392159395190265530403376210585523170287483 : Int) * 1099511627776 ≤ (1653644020669 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7391711904557870327902380007878034462254261761551494414954604480639362729829785733108363888194672318234628997070703661174042695681564993034408227320056976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G011082E0AtanPositive.hi) = N3.frac (1653644020669) 1099511627776 := root129_rup_cert (1653644020669 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082E0AtanValue.lo = N3.frac (1653644020667) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G011082E0AtanValue.hi = N3.frac (1653644020669) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653644020667 : Int) * 1099511627776 = (1653644020667 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082E0AtanPositive.lo) = q11EdgeS002G011082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653644020669 : Int) * 1099511627776 = (1653644020669 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082E0AtanPositive.hi) = q11EdgeS002G011082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082E0 : EV := ⟨⟨((-63780873011 : Rat) / 1099511627776), ((-63780872693 : Rat) / 1099511627776)⟩, ⟨((7517292237 : Rat) / 8589934592), ((240553351617 : Rat) / 274877906944)⟩, ⟨((1653644020667 : Rat) / 1099511627776), ((1653644020669 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G011082E0AtU_exact : edge q11EdgeS002G011082E0U q11EdgeS002G011082Y = q11EdgeS002G011082E0 := by
  refine q11Edge082_exact q11EdgeS002G011082E0U q11EdgeS002G011082Y q11EdgeS002G011082E0LogArgument q11EdgeS002G011082E0AtanArgument q11EdgeS002G011082E0LogValue q11EdgeS002G011082E0AtanValue q11EdgeS002G011082E0
    q11EdgeS002G011082E0LogArgument_exact q11EdgeS002G011082E0AtanArgument_exact q11EdgeS002G011082E0LogValue_exact q11EdgeS002G011082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E0U = N3.frac (187942015806045377561) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (187942015806045377561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187942015806045377561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082E0LogValue.lo = N3.frac (7517292237) (4294967296) := rfl
  have hBridge25 : q11EdgeS002G011082E0LogValue.hi = N3.frac (240553351617) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (7517292237 : Int) * (8589934592 : Int) = (7517292237 : Int) * 2 * 4294967296 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.lo) = N3.frac (7517292237) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (240553351617 : Int) * (274877906944 : Int) = (240553351617 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.hi) = N3.frac (240553351617) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082E0AtanValue.lo = N3.frac (1653644020667) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G011082E0AtanValue.hi = N3.frac (1653644020669) (1099511627776) := rfl
  have hInt38 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((7517292237 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-1072642355 : Int) * 8589934592 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1072642355) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (134880950947323633245093888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187942015806045377561 : Int) * (-1072642355 : Int) * (134880950947323633245093888000 : Int) = (-40318913287528747404779039231 : Int) * 78511046564278445000 * 8589934592 := rfl
  have hBridge47 : (q11EdgeS002G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.lo) - (1 : Rat))) = N3.frac (-40318913287528747404779039231) (134880950947323633245093888000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (1653644020667 : Int) * (1079047607578589065960751104 : Int) = (259957517665184922661640625 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082E0AtanValue.lo) = N3.frac (259957517665184922661640625) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (134880950947323633245093888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (67440475473661816622546944000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-40318913287528747404779039231 : Int) * 1079047607578589065960751104 + (259957517665184922661640625 : Int) * 134880950947323633245093888000) * (67440475473661816622546944000 : Int) = (-3912111789690316036036980553 : Int) * 134880950947323633245093888000 * 1079047607578589065960751104 := rfl
  have hBridge57 : ((q11EdgeS002G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E0AtanValue.lo)) = N3.frac (-3912111789690316036036980553) (67440475473661816622546944000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((240553351617 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34324555327 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.hi) - (1 : Rat)) = N3.frac (-34324555327) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187942015806045377561 : Int) * (-34324555327 : Int) * (21580952151571781319215022080000 : Int) = (-6451026119802513063165148817447 : Int) * 78511046564278445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.hi) - (1 : Rat))) = N3.frac (-6451026119802513063165148817447) (21580952151571781319215022080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (1653644020669 : Int) * (1079047607578589065960751104 : Int) = (259957517665499328318984375 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082E0AtanValue.hi) = N3.frac (259957517665499328318984375) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21580952151571781319215022080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6451026119802513063165148817447 : Int) * 1079047607578589065960751104 + (259957517665499328318984375 : Int) * 21580952151571781319215022080000) * (21580952151571781319215022080000 : Int) = (-1251875766492526496785461317447 : Int) * 21580952151571781319215022080000 * 1079047607578589065960751104 := rfl
  have hBridge77 : ((q11EdgeS002G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E0AtanValue.hi)) = N3.frac (-1251875766492526496785461317447) (21580952151571781319215022080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (67440475473661816622546944000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-63780873011 : Int) * 67440475473661816622546944000 ≤ (-3912111789690316036036980553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63004441435339190689041743872 rfl
  have hInt80 : (-3912111789690316036036980553 : Int) * 1099511627776 < ((-63780873011 : Int)+1) * 67440475473661816622546944000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4436034038322625933505200127 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E0AtanValue.lo))) = N3.frac (-63780873011) 1099511627776 := root129_rdn_cert (-63780873011 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21580952151571781319215022080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-63780872693 : Int)-1) * 21580952151571781319215022080000 < (-1251875766492526496785461317447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5179689704267294699646644912127 rfl
  have hInt84 : (-1251875766492526496785461317447 : Int) * 1099511627776 ≤ (-63780872693 : Int) * 21580952151571781319215022080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16401262447304486619568377167872 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E0AtanValue.hi))) = N3.frac (-63780872693) 1099511627776 := root129_rup_cert (-63780872693 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082E0.g.lo = N3.frac (-63780873011) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-63780873011 : Int) * 1099511627776 = (-63780873011 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E0AtanValue.lo))) = q11EdgeS002G011082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082E0.g.hi = N3.frac (-63780872693) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-63780872693 : Int) * 1099511627776 = (-63780872693 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E0AtanValue.hi))) = q11EdgeS002G011082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082E0.l.lo = N3.frac (7517292237) (8589934592) := rfl
  have hInt97 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7517292237 : Int) * 8589934592 = (7517292237 : Int) * 8589934592 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.lo) = q11EdgeS002G011082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082E0.l.hi = N3.frac (240553351617) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (240553351617 : Int) * 274877906944 = (240553351617 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E0LogValue.hi) = q11EdgeS002G011082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082E0.a.lo = N3.frac (1653644020667) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653644020667 : Int) * 1099511627776 = (1653644020667 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G011082E0AtanValue.lo = q11EdgeS002G011082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082E0.a.hi = N3.frac (1653644020669) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653644020669 : Int) * 1099511627776 = (1653644020669 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G011082E0AtanValue.hi = q11EdgeS002G011082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082E0_exact : edge (q11EdgeS002G011082X) q11EdgeS002G011082Y = q11EdgeS002G011082E0 := by
  rw [q11EdgeS002G011082E0U_exact]
  exact q11EdgeS002G011082E0AtU_exact

end Li2Lean.P0.Q11Data
end
