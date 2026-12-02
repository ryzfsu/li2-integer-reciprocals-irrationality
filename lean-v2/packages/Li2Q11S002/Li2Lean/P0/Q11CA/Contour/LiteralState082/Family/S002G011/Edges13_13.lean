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
def q11EdgeS002G011082F04U : Rat := ((541241725345298380061 : Rat) / 78511046564278445000)
def q11EdgeS002G011082F04LogArgument : Rat := ((293100766722547015708362524222750802363721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082F04AtanArgument : Rat := ((541241725345298380061 : Rat) / 12576226293750000000)
theorem q11EdgeS002G011082F04U_exact : q11EdgeS002G011082X + frequencyEdge 4 = q11EdgeS002G011082F04U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 2 + (9 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (541241725345298380061 : Int) * 78511046564278445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G011082X + frequencyEdge 4) = N3.frac (541241725345298380061) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082F04U = N3.frac (541241725345298380061) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (541241725345298380061 : Int) * 78511046564278445000 = (541241725345298380061 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X + frequencyEdge 4) = q11EdgeS002G011082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082F04LogArgument_exact : q11EdgeS002G011082F04U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082F04LogArgument := by
  have hBridge1 : q11EdgeS002G011082F04U = N3.frac (541241725345298380061) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (541241725345298380061 : Int) * (541241725345298380061 : Int) * (6163984432618298222817103491618025000000 : Int) = (292942605254755406847073461722750802363721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082F04U * q11EdgeS002G011082F04U) = N3.frac (292942605254755406847073461722750802363721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04U ^ 2) = (q11EdgeS002G011082F04U * q11EdgeS002G011082F04U) := pow_two q11EdgeS002G011082F04U
  have hBridge8 : (q11EdgeS002G011082F04U ^ 2) = N3.frac (292942605254755406847073461722750802363721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((292942605254755406847073461722750802363721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (293100766722547015708362524222750802363721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082F04U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (293100766722547015708362524222750802363721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082F04LogArgument = N3.frac (293100766722547015708362524222750802363721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (293100766722547015708362524222750802363721 : Int) * 6163984432618298222817103491618025000000 = (293100766722547015708362524222750802363721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082F04U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082F04AtanArgument_exact : q11EdgeS002G011082F04U / q11EdgeS002G011082Y = q11EdgeS002G011082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G011082F04U = N3.frac (541241725345298380061) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (541241725345298380061 : Int) * 15702209312855689 * (12576226293750000000 : Int) = (541241725345298380061 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082F04U / q11EdgeS002G011082Y) = N3.frac (541241725345298380061) (12576226293750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082F04AtanArgument = N3.frac (541241725345298380061) (12576226293750000000) := rfl
  have hInt10 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (541241725345298380061 : Int) * 12576226293750000000 = (541241725345298380061 : Int) * 12576226293750000000 := rfl
  have hBridge13 : (q11EdgeS002G011082F04U / q11EdgeS002G011082Y) = q11EdgeS002G011082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082F04LogK : Int := 6
def q11EdgeS002G011082F04LogDown : Rat := ((408455998313 : Rat) / 549755813888)
def q11EdgeS002G011082F04LogUp : Rat := ((816911996627 : Rat) / 1099511627776)
def q11EdgeS002G011082F04LogY : Rat := ((-141299815575 : Rat) / 958211812201)
theorem q11EdgeS002G011082F04LogK_exact : logRed q11EdgeS002G011082F04LogArgument = q11EdgeS002G011082F04LogK := by
  have hBridge1 : q11EdgeS002G011082F04LogArgument = N3.frac (293100766722547015708362524222750802363721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2206260546337326747352089662184989386681 : Int) * 293100766722547015708362524222750802363721 + (-104908872627780667984792244007365721156915 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082F04LogArgument.num = (293100766722547015708362524222750802363721 : Int) ∧ q11EdgeS002G011082F04LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (2206260546337326747352089662184989386681) (-104908872627780667984792244007365721156915) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 293100766722547015708362524222750802363721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (293100766722547015708362524222750802363721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 293100766722547015708362524222750802363721 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6163984432618298222817103491618025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6163984432618298222817103491618025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6163984432618298222817103491618025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197247501843785543130147311731776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (293100766722547015708362524222750802363721 : Int) * 1 * (197247501843785543130147311731776800000000 : Int) = (293100766722547015708362524222750802363721 : Int) * 6163984432618298222817103491618025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082F04LogArgument / pow2z (5 : Int)) = N3.frac (293100766722547015708362524222750802363721) (197247501843785543130147311731776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197247501843785543130147311731776800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197247501843785543130147311731776799999999 rfl
  have hInt41 : (4 : Int) * 197247501843785543130147311731776800000000 < (293100766722547015708362524222750802363721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90312292792498874604498325741145207091162 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G011082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G011082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 293100766722547015708362524222750802363721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G011082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G011082F04LogDown_exact : rdn (q11EdgeS002G011082F04LogArgument / pow2z q11EdgeS002G011082F04LogK) = q11EdgeS002G011082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogArgument = N3.frac (293100766722547015708362524222750802363721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394495003687571086260294623463553600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293100766722547015708362524222750802363721 : Int) * 1 * (394495003687571086260294623463553600000000 : Int) = (293100766722547015708362524222750802363721 : Int) * 6163984432618298222817103491618025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F04LogArgument / pow2z q11EdgeS002G011082F04LogK) = N3.frac (293100766722547015708362524222750802363721) (394495003687571086260294623463553600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394495003687571086260294623463553600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816911996626 : Int) * 394495003687571086260294623463553600000000 ≤ (293100766722547015708362524222750802363721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106393024987764303048525002174791518314496 rfl
  have hInt18 : (293100766722547015708362524222750802363721 : Int) * 1099511627776 < ((816911996626 : Int)+1) * 394495003687571086260294623463553600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288101978699806783211769621288762081685503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082F04LogArgument / pow2z q11EdgeS002G011082F04LogK)) = N3.frac (816911996626) 1099511627776 := root129_rdn_cert (816911996626 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F04LogDown = N3.frac (408455998313) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816911996626 : Int) * 549755813888 = (408455998313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082F04LogArgument / pow2z q11EdgeS002G011082F04LogK)) = q11EdgeS002G011082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F04LogUp_exact : rup (q11EdgeS002G011082F04LogArgument / pow2z q11EdgeS002G011082F04LogK) = q11EdgeS002G011082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogArgument = N3.frac (293100766722547015708362524222750802363721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394495003687571086260294623463553600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293100766722547015708362524222750802363721 : Int) * 1 * (394495003687571086260294623463553600000000 : Int) = (293100766722547015708362524222750802363721 : Int) * 6163984432618298222817103491618025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F04LogArgument / pow2z q11EdgeS002G011082F04LogK) = N3.frac (293100766722547015708362524222750802363721) (394495003687571086260294623463553600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394495003687571086260294623463553600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816911996627 : Int)-1) * 394495003687571086260294623463553600000000 < (293100766722547015708362524222750802363721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106393024987764303048525002174791518314495 rfl
  have hInt18 : (293100766722547015708362524222750802363721 : Int) * 1099511627776 ≤ (816911996627 : Int) * 394495003687571086260294623463553600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288101978699806783211769621288762081685504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082F04LogArgument / pow2z q11EdgeS002G011082F04LogK)) = N3.frac (816911996627) 1099511627776 := root129_rup_cert (816911996627 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F04LogUp = N3.frac (816911996627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816911996627 : Int) * 1099511627776 = (816911996627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082F04LogArgument / pow2z q11EdgeS002G011082F04LogK)) = q11EdgeS002G011082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F04LogY_exact : logCoordinate q11EdgeS002G011082F04LogDown = q11EdgeS002G011082F04LogY := by
  have hBridge1 : q11EdgeS002G011082F04LogDown = N3.frac (408455998313) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408455998313 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141299815575 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082F04LogDown - (1 : Rat)) = N3.frac (-141299815575) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408455998313 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958211812201 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082F04LogDown + (1 : Rat)) = N3.frac (958211812201) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141299815575 : Int) * 549755813888 * (958211812201 : Int) = (-141299815575 : Int) * 549755813888 * (958211812201 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082F04LogDown - (1 : Rat)) / (q11EdgeS002G011082F04LogDown + (1 : Rat))) = N3.frac (-141299815575) (958211812201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082F04LogDown = ((q11EdgeS002G011082F04LogDown - (1 : Rat)) / (q11EdgeS002G011082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082F04LogDown = N3.frac (-141299815575) (958211812201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt23 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141299815575 : Int) * 958211812201 = (-141299815575 : Int) * 958211812201 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082F04LogDown = q11EdgeS002G011082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082F04LogH0 : Rat := ((7230791986594347531267652024045041449100145149185498502404299883844330650394977242213762789347236947698500746517133437636 : Rat) / 7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011)
def q11EdgeS002G011082F04LogH1 : Rat := ((7921415860415141395109943719756540916304603236103469043377605306855744544909262950027352877197611 : Rat) / 23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833)
def q11EdgeS002G011082F04LogH2 : Rat := ((8649078056223942086785591122478190343218601156560187667758868961798258336 : Rat) / 42572760442312960496116629912850327370663519489822315769798355619491026055)
def q11EdgeS002G011082F04LogH3 : Rat := ((1347574954124608136700380990116998531231498383473 : Rat) / 9273395154170930258066549965289581049776775176811)
def q11EdgeS002G011082F04LogH4 : Rat := ((10279559388390530530334036 : Rat) / 90898817827110924753975699)
def q11EdgeS002G011082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F04LogP1 : Rat := ((19965637881529012580625 : Rat) / 918169877041524492464401)
def q11EdgeS002G011082F04LogP2 : Rat := ((398626696016346317399783987621709522125390625 : Rat) / 843035923106448205278777269571780095434252288801)
def q11EdgeS002G011082F04LogP3 : Rat := ((7958836262572714367057601377028613800034420304995954054367431640625 : Rat) / 774050189860235645383938725688187770375700354360405741269061011263473201)
def q11EdgeS002G011082F04LogP4 : Rat := ((158903242776908572993953606291228410099371041726125490218985735891225325079785308837890625 : Rat) / 710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601)
def q11EdgeS002G011082F04LogP5 : Rat := ((3172604603484447251572827001083927442489053421489546802348808793971848486433382702994884910884060764312744140625 : Rat) / 652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001)
def q11EdgeS002G011082F04LogP6 : Rat := ((63343074654442412388940833910707119607984982048485745506313467617522522739820601789294470411841674777949987480231685698032379150390625 : Rat) / 599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401)
theorem q11EdgeS002G011082F04LogH6_exact : hsum (q11EdgeS002G011082F04LogY ^ 2) 6 0 = q11EdgeS002G011082F04LogH6 := by
  have hBridge1 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt2 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge6 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge8 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082F04LogH5_exact : hsum (q11EdgeS002G011082F04LogY ^ 2) 5 1 = q11EdgeS002G011082F04LogH5 := by
  have hBridge1 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt2 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge6 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge8 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19965637881529012580625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 918169877041524492464401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH6)) = q11EdgeS002G011082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 5 0 q11EdgeS002G011082F04LogH6 q11EdgeS002G011082F04LogH5 q11EdgeS002G011082F04LogH6_exact hBridge32
theorem q11EdgeS002G011082F04LogH4_exact : hsum (q11EdgeS002G011082F04LogY ^ 2) 4 2 = q11EdgeS002G011082F04LogH4 := by
  have hBridge1 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt2 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge6 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge8 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogH4 = N3.frac (10279559388390530530334036) (90898817827110924753975699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10099868647456769417108411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19965637881529012580625 : Int) * (1 : Int) * (10099868647456769417108411 : Int) = (19965637881529012580625 : Int) * 918169877041524492464401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH5) = N3.frac (19965637881529012580625) (10099868647456769417108411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10099868647456769417108411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90898817827110924753975699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10099868647456769417108411 + (19965637881529012580625 : Int) * 9) * (90898817827110924753975699 : Int) = (10279559388390530530334036 : Int) * 9 * 10099868647456769417108411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH5)) = N3.frac (10279559388390530530334036) (90898817827110924753975699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90898817827110924753975699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90898817827110924753975699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10279559388390530530334036 : Int) * 90898817827110924753975699 = (10279559388390530530334036 : Int) * 90898817827110924753975699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH5)) = q11EdgeS002G011082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 4 1 q11EdgeS002G011082F04LogH5 q11EdgeS002G011082F04LogH4 q11EdgeS002G011082F04LogH5_exact hBridge32
theorem q11EdgeS002G011082F04LogH3_exact : hsum (q11EdgeS002G011082F04LogY ^ 2) 3 3 = q11EdgeS002G011082F04LogH3 := by
  have hBridge1 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt2 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge6 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge8 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogH3 = N3.frac (1347574954124608136700380990116998531231498383473) (9273395154170930258066549965289581049776775176811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F04LogH4 = N3.frac (10279559388390530530334036) (90898817827110924753975699) := rfl
  have hInt19 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90898817827110924753975699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9273395154170930258066549965289581049776775176811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19965637881529012580625 : Int) * (10279559388390530530334036 : Int) * (9273395154170930258066549965289581049776775176811 : Int) = (22804217814475242690873852218486952691959072500 : Int) * 918169877041524492464401 * 90898817827110924753975699 := rfl
  have hBridge23 : ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH4) = N3.frac (22804217814475242690873852218486952691959072500) (9273395154170930258066549965289581049776775176811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9273395154170930258066549965289581049776775176811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9273395154170930258066549965289581049776775176811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9273395154170930258066549965289581049776775176811 + (22804217814475242690873852218486952691959072500 : Int) * 7) * (9273395154170930258066549965289581049776775176811 : Int) = (1347574954124608136700380990116998531231498383473 : Int) * 7 * 9273395154170930258066549965289581049776775176811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH4)) = N3.frac (1347574954124608136700380990116998531231498383473) (9273395154170930258066549965289581049776775176811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9273395154170930258066549965289581049776775176811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9273395154170930258066549965289581049776775176811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1347574954124608136700380990116998531231498383473 : Int) * 9273395154170930258066549965289581049776775176811 = (1347574954124608136700380990116998531231498383473 : Int) * 9273395154170930258066549965289581049776775176811 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH4)) = q11EdgeS002G011082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 3 2 q11EdgeS002G011082F04LogH4 q11EdgeS002G011082F04LogH3 q11EdgeS002G011082F04LogH4_exact hBridge32
theorem q11EdgeS002G011082F04LogH2_exact : hsum (q11EdgeS002G011082F04LogY ^ 2) 2 4 = q11EdgeS002G011082F04LogH2 := by
  have hBridge1 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt2 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge6 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge8 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogH2 = N3.frac (8649078056223942086785591122478190343218601156560187667758868961798258336) (42572760442312960496116629912850327370663519489822315769798355619491026055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F04LogH3 = N3.frac (1347574954124608136700380990116998531231498383473) (9273395154170930258066549965289581049776775176811) := rfl
  have hInt19 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9273395154170930258066549965289581049776775176811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8514552088462592099223325982570065474132703897964463153959671123898205211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19965637881529012580625 : Int) * (1347574954124608136700380990116998531231498383473 : Int) * (8514552088462592099223325982570065474132703897964463153959671123898205211 : Int) = (26905193552269997512453027981624973817179451719144902759839567580010625 : Int) * 918169877041524492464401 * 9273395154170930258066549965289581049776775176811 := rfl
  have hBridge23 : ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH3) = N3.frac (26905193552269997512453027981624973817179451719144902759839567580010625) (8514552088462592099223325982570065474132703897964463153959671123898205211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8514552088462592099223325982570065474132703897964463153959671123898205211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42572760442312960496116629912850327370663519489822315769798355619491026055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8514552088462592099223325982570065474132703897964463153959671123898205211 + (26905193552269997512453027981624973817179451719144902759839567580010625 : Int) * 5) * (42572760442312960496116629912850327370663519489822315769798355619491026055 : Int) = (8649078056223942086785591122478190343218601156560187667758868961798258336 : Int) * 5 * 8514552088462592099223325982570065474132703897964463153959671123898205211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH3)) = N3.frac (8649078056223942086785591122478190343218601156560187667758868961798258336) (42572760442312960496116629912850327370663519489822315769798355619491026055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42572760442312960496116629912850327370663519489822315769798355619491026055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42572760442312960496116629912850327370663519489822315769798355619491026055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8649078056223942086785591122478190343218601156560187667758868961798258336 : Int) * 42572760442312960496116629912850327370663519489822315769798355619491026055 = (8649078056223942086785591122478190343218601156560187667758868961798258336 : Int) * 42572760442312960496116629912850327370663519489822315769798355619491026055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH3)) = q11EdgeS002G011082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 2 3 q11EdgeS002G011082F04LogH3 q11EdgeS002G011082F04LogH2 q11EdgeS002G011082F04LogH3_exact hBridge32
theorem q11EdgeS002G011082F04LogH1_exact : hsum (q11EdgeS002G011082F04LogY ^ 2) 1 5 = q11EdgeS002G011082F04LogH1 := by
  have hBridge1 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt2 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge6 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge8 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogH1 = N3.frac (7921415860415141395109943719756540916304603236103469043377605306855744544909262950027352877197611) (23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F04LogH2 = N3.frac (8649078056223942086785591122478190343218601156560187667758868961798258336) (42572760442312960496116629912850327370663519489822315769798355619491026055) := rfl
  have hInt19 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42572760442312960496116629912850327370663519489822315769798355619491026055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7817805244127353760880167715304839599714406052523072330644279288229554624173596307707978210193611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19965637881529012580625 : Int) * (8649078056223942086785591122478190343218601156560187667758868961798258336 : Int) * (7817805244127353760880167715304839599714406052523072330644279288229554624173596307707978210193611 : Int) = (34536872095929211409925334817233772196732394526798904244442006208729973578555547439791555668000 : Int) * 918169877041524492464401 * 42572760442312960496116629912850327370663519489822315769798355619491026055 := rfl
  have hBridge23 : ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH2) = N3.frac (34536872095929211409925334817233772196732394526798904244442006208729973578555547439791555668000) (7817805244127353760880167715304839599714406052523072330644279288229554624173596307707978210193611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7817805244127353760880167715304839599714406052523072330644279288229554624173596307707978210193611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7817805244127353760880167715304839599714406052523072330644279288229554624173596307707978210193611 + (34536872095929211409925334817233772196732394526798904244442006208729973578555547439791555668000 : Int) * 3) * (23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833 : Int) = (7921415860415141395109943719756540916304603236103469043377605306855744544909262950027352877197611 : Int) * 3 * 7817805244127353760880167715304839599714406052523072330644279288229554624173596307707978210193611 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH2)) = N3.frac (7921415860415141395109943719756540916304603236103469043377605306855744544909262950027352877197611) (23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7921415860415141395109943719756540916304603236103469043377605306855744544909262950027352877197611 : Int) * 23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833 = (7921415860415141395109943719756540916304603236103469043377605306855744544909262950027352877197611 : Int) * 23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH2)) = q11EdgeS002G011082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 1 4 q11EdgeS002G011082F04LogH2 q11EdgeS002G011082F04LogH1 q11EdgeS002G011082F04LogH2_exact hBridge32
theorem q11EdgeS002G011082F04LogH0_exact : hsum (q11EdgeS002G011082F04LogY ^ 2) 0 6 = q11EdgeS002G011082F04LogH0 := by
  have hBridge1 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt2 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge6 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge8 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F04LogH0 = N3.frac (7230791986594347531267652024045041449100145149185498502404299883844330650394977242213762789347236947698500746517133437636) (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F04LogH1 = N3.frac (7921415860415141395109943719756540916304603236103469043377605306855744544909262950027352877197611) (23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833) := rfl
  have hInt19 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19965637881529012580625 : Int) * (7921415860415141395109943719756540916304603236103469043377605306855744544909262950027352877197611 : Int) * (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 : Int) = (52718706859349761356900099741400205166294852137426769554822857009925889779337312829721380663597211221402039304398295625 : Int) * 918169877041524492464401 * 23453415732382061282640503145914518799143218157569216991932837864688663872520788923123934630580833 := rfl
  have hBridge23 : ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH1) = N3.frac (52718706859349761356900099741400205166294852137426769554822857009925889779337312829721380663597211221402039304398295625) (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 + (52718706859349761356900099741400205166294852137426769554822857009925889779337312829721380663597211221402039304398295625 : Int) * 1) * (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 : Int) = (7230791986594347531267652024045041449100145149185498502404299883844330650394977242213762789347236947698500746517133437636 : Int) * 1 * 7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH1)) = N3.frac (7230791986594347531267652024045041449100145149185498502404299883844330650394977242213762789347236947698500746517133437636) (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7230791986594347531267652024045041449100145149185498502404299883844330650394977242213762789347236947698500746517133437636 : Int) * 7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 = (7230791986594347531267652024045041449100145149185498502404299883844330650394977242213762789347236947698500746517133437636 : Int) * 7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F04LogY ^ 2) * q11EdgeS002G011082F04LogH1)) = q11EdgeS002G011082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 0 5 q11EdgeS002G011082F04LogH1 q11EdgeS002G011082F04LogH0 q11EdgeS002G011082F04LogH1_exact hBridge32
theorem q11EdgeS002G011082F04LogP0_exact : (q11EdgeS002G011082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F04LogP0 := by
  have hBridge1 : q11EdgeS002G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082F04LogP1_exact : (q11EdgeS002G011082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F04LogP1 := by
  have hBridge1 : q11EdgeS002G011082F04LogP1 = N3.frac (19965637881529012580625) (918169877041524492464401) := rfl
  have hBridge2 : q11EdgeS002G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt4 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge8 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge10 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19965637881529012580625 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 1 * 918169877041524492464401 := rfl
  have hBridge15 : (q11EdgeS002G011082F04LogP0 * (q11EdgeS002G011082F04LogY ^ 2)) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19965637881529012580625 : Int) * 918169877041524492464401 = (19965637881529012580625 : Int) * 918169877041524492464401 := rfl
  have hBridge19 : (q11EdgeS002G011082F04LogP0 * (q11EdgeS002G011082F04LogY ^ 2)) = q11EdgeS002G011082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 0 q11EdgeS002G011082F04LogP0 q11EdgeS002G011082F04LogP1 q11EdgeS002G011082F04LogP0_exact hBridge19
theorem q11EdgeS002G011082F04LogP2_exact : (q11EdgeS002G011082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F04LogP2 := by
  have hBridge1 : q11EdgeS002G011082F04LogP2 = N3.frac (398626696016346317399783987621709522125390625) (843035923106448205278777269571780095434252288801) := rfl
  have hBridge2 : q11EdgeS002G011082F04LogP1 = N3.frac (19965637881529012580625) (918169877041524492464401) := rfl
  have hBridge3 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt4 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge8 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge10 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge9.trans hBridge8
  have hInt11 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843035923106448205278777269571780095434252288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19965637881529012580625 : Int) * (19965637881529012580625 : Int) * (843035923106448205278777269571780095434252288801 : Int) = (398626696016346317399783987621709522125390625 : Int) * 918169877041524492464401 * 918169877041524492464401 := rfl
  have hBridge15 : (q11EdgeS002G011082F04LogP1 * (q11EdgeS002G011082F04LogY ^ 2)) = N3.frac (398626696016346317399783987621709522125390625) (843035923106448205278777269571780095434252288801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843035923106448205278777269571780095434252288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843035923106448205278777269571780095434252288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (398626696016346317399783987621709522125390625 : Int) * 843035923106448205278777269571780095434252288801 = (398626696016346317399783987621709522125390625 : Int) * 843035923106448205278777269571780095434252288801 := rfl
  have hBridge19 : (q11EdgeS002G011082F04LogP1 * (q11EdgeS002G011082F04LogY ^ 2)) = q11EdgeS002G011082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 1 q11EdgeS002G011082F04LogP1 q11EdgeS002G011082F04LogP2 q11EdgeS002G011082F04LogP1_exact hBridge19
theorem q11EdgeS002G011082F04LogP3_exact : (q11EdgeS002G011082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F04LogP3 := by
  have hBridge1 : q11EdgeS002G011082F04LogP3 = N3.frac (7958836262572714367057601377028613800034420304995954054367431640625) (774050189860235645383938725688187770375700354360405741269061011263473201) := rfl
  have hBridge2 : q11EdgeS002G011082F04LogP2 = N3.frac (398626696016346317399783987621709522125390625) (843035923106448205278777269571780095434252288801) := rfl
  have hBridge3 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt4 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge8 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge10 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge9.trans hBridge8
  have hInt11 : (843035923106448205278777269571780095434252288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (774050189860235645383938725688187770375700354360405741269061011263473201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (398626696016346317399783987621709522125390625 : Int) * (19965637881529012580625 : Int) * (774050189860235645383938725688187770375700354360405741269061011263473201 : Int) = (7958836262572714367057601377028613800034420304995954054367431640625 : Int) * 843035923106448205278777269571780095434252288801 * 918169877041524492464401 := rfl
  have hBridge15 : (q11EdgeS002G011082F04LogP2 * (q11EdgeS002G011082F04LogY ^ 2)) = N3.frac (7958836262572714367057601377028613800034420304995954054367431640625) (774050189860235645383938725688187770375700354360405741269061011263473201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774050189860235645383938725688187770375700354360405741269061011263473201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (774050189860235645383938725688187770375700354360405741269061011263473201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7958836262572714367057601377028613800034420304995954054367431640625 : Int) * 774050189860235645383938725688187770375700354360405741269061011263473201 = (7958836262572714367057601377028613800034420304995954054367431640625 : Int) * 774050189860235645383938725688187770375700354360405741269061011263473201 := rfl
  have hBridge19 : (q11EdgeS002G011082F04LogP2 * (q11EdgeS002G011082F04LogY ^ 2)) = q11EdgeS002G011082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 2 q11EdgeS002G011082F04LogP2 q11EdgeS002G011082F04LogP3 q11EdgeS002G011082F04LogP2_exact hBridge19
theorem q11EdgeS002G011082F04LogP4_exact : (q11EdgeS002G011082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F04LogP4 := by
  have hBridge1 : q11EdgeS002G011082F04LogP4 = N3.frac (158903242776908572993953606291228410099371041726125490218985735891225325079785308837890625) (710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601) := rfl
  have hBridge2 : q11EdgeS002G011082F04LogP3 = N3.frac (7958836262572714367057601377028613800034420304995954054367431640625) (774050189860235645383938725688187770375700354360405741269061011263473201) := rfl
  have hBridge3 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt4 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge8 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge10 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge9.trans hBridge8
  have hInt11 : (774050189860235645383938725688187770375700354360405741269061011263473201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7958836262572714367057601377028613800034420304995954054367431640625 : Int) * (19965637881529012580625 : Int) * (710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601 : Int) = (158903242776908572993953606291228410099371041726125490218985735891225325079785308837890625 : Int) * 774050189860235645383938725688187770375700354360405741269061011263473201 * 918169877041524492464401 := rfl
  have hBridge15 : (q11EdgeS002G011082F04LogP3 * (q11EdgeS002G011082F04LogY ^ 2)) = N3.frac (158903242776908572993953606291228410099371041726125490218985735891225325079785308837890625) (710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158903242776908572993953606291228410099371041726125490218985735891225325079785308837890625 : Int) * 710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601 = (158903242776908572993953606291228410099371041726125490218985735891225325079785308837890625 : Int) * 710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601 := rfl
  have hBridge19 : (q11EdgeS002G011082F04LogP3 * (q11EdgeS002G011082F04LogY ^ 2)) = q11EdgeS002G011082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 3 q11EdgeS002G011082F04LogP3 q11EdgeS002G011082F04LogP4 q11EdgeS002G011082F04LogP3_exact hBridge19
theorem q11EdgeS002G011082F04LogP5_exact : (q11EdgeS002G011082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F04LogP5 := by
  have hBridge1 : q11EdgeS002G011082F04LogP5 = N3.frac (3172604603484447251572827001083927442489053421489546802348808793971848486433382702994884910884060764312744140625) (652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001) := rfl
  have hBridge2 : q11EdgeS002G011082F04LogP4 = N3.frac (158903242776908572993953606291228410099371041726125490218985735891225325079785308837890625) (710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601) := rfl
  have hBridge3 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt4 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge8 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge10 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge9.trans hBridge8
  have hInt11 : (710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158903242776908572993953606291228410099371041726125490218985735891225325079785308837890625 : Int) * (19965637881529012580625 : Int) * (652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001 : Int) = (3172604603484447251572827001083927442489053421489546802348808793971848486433382702994884910884060764312744140625 : Int) * 710709567647941250989106155936803599974036913865733848240389026202686784015781482518907110017601 * 918169877041524492464401 := rfl
  have hBridge15 : (q11EdgeS002G011082F04LogP4 * (q11EdgeS002G011082F04LogY ^ 2)) = N3.frac (3172604603484447251572827001083927442489053421489546802348808793971848486433382702994884910884060764312744140625) (652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3172604603484447251572827001083927442489053421489546802348808793971848486433382702994884910884060764312744140625 : Int) * 652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001 = (3172604603484447251572827001083927442489053421489546802348808793971848486433382702994884910884060764312744140625 : Int) * 652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001 := rfl
  have hBridge19 : (q11EdgeS002G011082F04LogP4 * (q11EdgeS002G011082F04LogY ^ 2)) = q11EdgeS002G011082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 4 q11EdgeS002G011082F04LogP4 q11EdgeS002G011082F04LogP5 q11EdgeS002G011082F04LogP4_exact hBridge19
theorem q11EdgeS002G011082F04LogP6_exact : (q11EdgeS002G011082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F04LogP6 := by
  have hBridge1 : q11EdgeS002G011082F04LogP6 = N3.frac (63343074654442412388940833910707119607984982048485745506313467617522522739820601789294470411841674777949987480231685698032379150390625) (599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401) := rfl
  have hBridge2 : q11EdgeS002G011082F04LogP5 = N3.frac (3172604603484447251572827001083927442489053421489546802348808793971848486433382702994884910884060764312744140625) (652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001) := rfl
  have hBridge3 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hInt4 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge8 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge10 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge9.trans hBridge8
  have hInt11 : (652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3172604603484447251572827001083927442489053421489546802348808793971848486433382702994884910884060764312744140625 : Int) * (19965637881529012580625 : Int) * (599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401 : Int) = (63343074654442412388940833910707119607984982048485745506313467617522522739820601789294470411841674777949987480231685698032379150390625 : Int) * 652552116339545251810068356754876476721259117913461066622679729712218614601421811762185582607603612407008973382975922001 * 918169877041524492464401 := rfl
  have hBridge15 : (q11EdgeS002G011082F04LogP5 * (q11EdgeS002G011082F04LogY ^ 2)) = N3.frac (63343074654442412388940833910707119607984982048485745506313467617522522739820601789294470411841674777949987480231685698032379150390625) (599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63343074654442412388940833910707119607984982048485745506313467617522522739820601789294470411841674777949987480231685698032379150390625 : Int) * 599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401 = (63343074654442412388940833910707119607984982048485745506313467617522522739820601789294470411841674777949987480231685698032379150390625 : Int) * 599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401 := rfl
  have hBridge19 : (q11EdgeS002G011082F04LogP5 * (q11EdgeS002G011082F04LogY ^ 2)) = q11EdgeS002G011082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04LogY ^ 2) 5 q11EdgeS002G011082F04LogP5 q11EdgeS002G011082F04LogP6 q11EdgeS002G011082F04LogP5_exact hBridge19
def q11EdgeS002G011082F04LogPositive : QI := ⟨((1061521596591 : Rat) / 274877906944), ((4246086386437 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082F04LogPositive_exact : logPos q11EdgeS002G011082F04LogArgument q11EdgeS002G011082F04LogK = q11EdgeS002G011082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082F04LogArgument q11EdgeS002G011082F04LogK q11EdgeS002G011082F04LogDown q11EdgeS002G011082F04LogUp q11EdgeS002G011082F04LogY q11EdgeS002G011082F04LogH0 q11EdgeS002G011082F04LogP6 q11EdgeS002G011082F04LogPositive
    q11EdgeS002G011082F04LogDown_exact q11EdgeS002G011082F04LogUp_exact q11EdgeS002G011082F04LogY_exact q11EdgeS002G011082F04LogH0_exact q11EdgeS002G011082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F04LogDown = N3.frac (408455998313) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G011082F04LogUp = N3.frac (816911996627) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082F04LogY = N3.frac (-141299815575) (958211812201) := rfl
  have hBridge7 : q11EdgeS002G011082F04LogH0 = N3.frac (7230791986594347531267652024045041449100145149185498502404299883844330650394977242213762789347236947698500746517133437636) (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011) := rfl
  have hBridge8 : q11EdgeS002G011082F04LogP6 = N3.frac (63343074654442412388940833910707119607984982048485745506313467617522522739820601789294470411841674777949987480231685698032379150390625) (599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408455998313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408455998312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958211812201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958211812200 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141299815575 : Int) * 1 < (0 : Int) * 958211812201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141299815574 rfl
  have hBridge16 : q11EdgeS002G011082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082F04LogY) = N3.frac (141299815575) (958211812201) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141299815575) (958211812201))
  have hInt18 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141299815575 : Int) * (7230791986594347531267652024045041449100145149185498502404299883844330650394977242213762789347236947698500746517133437636 : Int) * (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 : Int) = (-1021709574166969178505575776960839822251081259285641799854166267674197842910130085231126786861562155345624076186870778315632563980700 : Int) * 958211812201 * 7178073279734997769910751924303641243933850297048071732849477026834404760615639929384041408683639736477098707212735142011 := rfl
  have hBridge22 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0) = N3.frac (-1021709574166969178505575776960839822251081259285641799854166267674197842910130085231126786861562155345624076186870778315632563980700) (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1021709574166969178505575776960839822251081259285641799854166267674197842910130085231126786861562155345624076186870778315632563980700 : Int) * (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 : Int) = (-2043419148333938357011151553921679644502162518571283599708332535348395685820260170462253573723124310691248152373741556631265127961400 : Int) * 1 * 6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) = N3.frac (-2043419148333938357011151553921679644502162518571283599708332535348395685820260170462253573723124310691248152373741556631265127961400) (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (574116149236091412739469009684037473772068296655941248717635626810386525534156437285149529646987218407691427872751332941109976725230942500314478858651078601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141299815575 : Int) * (63343074654442412388940833910707119607984982048485745506313467617522522739820601789294470411841674777949987480231685698032379150390625 : Int) * (574116149236091412739469009684037473772068296655941248717635626810386525534156437285149529646987218407691427872751332941109976725230942500314478858651078601 : Int) = (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375 : Int) * 958211812201 * 599153696422666849527954861955843377266720416743652545322788679211675175021334142253154949684656020000174625120062946262216734734350549645186401 := rfl
  have hBridge32 : ((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) = N3.frac (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375) (574116149236091412739469009684037473772068296655941248717635626810386525534156437285149529646987218407691427872751332941109976725230942500314478858651078601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958211812201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141299815575 : Int) * (-141299815575 : Int) * (918169877041524492464401 : Int) = (19965637881529012580625 : Int) * 958211812201 * 958211812201 := rfl
  have hBridge37 : (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) = N3.frac (19965637881529012580625) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082F04LogY ^ 2) = (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogY) := pow_two q11EdgeS002G011082F04LogY
  have hBridge39 : (q11EdgeS002G011082F04LogY ^ 2) = N3.frac (19965637881529012580625) (918169877041524492464401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 918169877041524492464401 - (19965637881529012580625 : Int) * 1) * (918169877041524492464401 : Int) = (898204239159995479883776 : Int) * 1 * 918169877041524492464401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2)) = N3.frac (898204239159995479883776) (918169877041524492464401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (574116149236091412739469009684037473772068296655941248717635626810386525534156437285149529646987218407691427872751332941109976725230942500314478858651078601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (918169877041524492464401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (561631972370564303446077334803321843858671505717210257397831540672659477778872221575770035678043010379505415259339249069734198496395706273119961563818622976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (898204239159995479883776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375 : Int) * 918169877041524492464401 * (561631972370564303446077334803321843858671505717210257397831540672659477778872221575770035678043010379505415259339249069734198496395706273119961563818622976 : Int) = (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375 : Int) * 574116149236091412739469009684037473772068296655941248717635626810386525534156437285149529646987218407691427872751332941109976725230942500314478858651078601 * (898204239159995479883776 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))) = N3.frac (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375) (561631972370564303446077334803321843858671505717210257397831540672659477778872221575770035678043010379505415259339249069734198496395706273119961563818622976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (561631972370564303446077334803321843858671505717210257397831540672659477778872221575770035678043010379505415259339249069734198496395706273119961563818622976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375 : Int) * (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) = (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375 : Int) * 1 * 561631972370564303446077334803321843858671505717210257397831540672659477778872221575770035678043010379505415259339249069734198496395706273119961563818622976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2)))) = N3.frac (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375) (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G011082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G011082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G011082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((816911996627 : Int) * 549755813888 - (408455998313 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G011082F04LogUp - q11EdgeS002G011082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816911996626 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408455998313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (816911996626 : Int) = (1 : Int) * 1099511627776 * (408455998313 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082F04LogUp - q11EdgeS002G011082F04LogDown) / q11EdgeS002G011082F04LogDown) = N3.frac (1) (816911996626) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2043419148333938357011151553921679644502162518571283599708332535348395685820260170462253573723124310691248152373741556631265127961400 : Int) * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 - (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375 : Int) * 6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211) * (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) = (-83427624618689048724512397753576191242489456462675140220975519005539387324915220355475782419604888794222968964920351330668077618107322898516554876245995575 : Int) * 6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) = N3.frac (-83427624618689048724512397753576191242489456462675140220975519005539387324915220355475782419604888794222968964920351330668077618107322898516554876245995575) (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-83427624618689048724512397753576191242489456462675140220975519005539387324915220355475782419604888794222968964920351330668077618107322898516554876245995575 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488) * (133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 : Int) = (517107596332666493771063248594744462347362623136842581934128493706423406106739524046311098720193872789816152906541091521166295457781641275634788669528495993770371028466013 : Int) * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) + ((q11EdgeS002G011082F04LogK : Rat) * L2.lo)) = N3.frac (517107596332666493771063248594744462347362623136842581934128493706423406106739524046311098720193872789816152906541091521166295457781641275634788669528495993770371028466013) (133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2043419148333938357011151553921679644502162518571283599708332535348395685820260170462253573723124310691248152373741556631265127961400 : Int) * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 + (8950364766626169725015435001169622018447744260820721548058477972494667101545394741412823678560522942223462307530296147403340314328670501708984375 : Int) * 6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211) * (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) = (-83427624600788319191260058303545321240150212425779651699334075909422431379925886152384992936779241437101923080473426715607485323300642269859213872828026825 : Int) * 6878114605486447822148875231421540051332820591301874975946339723438112492004653929158377987903975289790334835773069250052197397476211 * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) = N3.frac (-83427624600788319191260058303545321240150212425779651699334075909422431379925886152384992936779241437101923080473426715607485323300642269859213872828026825) (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816911996626 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-83427624600788319191260058303545321240150212425779651699334075909422431379925886152384992936779241437101923080473426715607485323300642269859213872828026825 : Int) * 816911996626 + (1 : Int) * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488) * (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) = (-83427624600444566146446045380579912151427129416494664055394271573885904069228316664872218535551219511138823648234397062469625095733893945610816616880443337 : Int) * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 * 816911996626 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) + ((q11EdgeS002G011082F04LogUp - q11EdgeS002G011082F04LogDown) / q11EdgeS002G011082F04LogDown)) = N3.frac (-83427624600444566146446045380579912151427129416494664055394271573885904069228316664872218535551219511138823648234397062469625095733893945610816616880443337) (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-83427624600444566146446045380579912151427129416494664055394271573885904069228316664872218535551219511138823648234397062469625095733893945610816616880443337 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488) * (133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 : Int) = (517107596341366140997278252700363879538582219546921794932116842642888247009010984728522756395646241501197805463780663712088540849699559814736837951056367772649231447115427 : Int) * 280815986185282151723038667401660921929335752858605128698915770336329738889436110787885017839021505189752707629669624534867099248197853136559980781909311488 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) + ((q11EdgeS002G011082F04LogUp - q11EdgeS002G011082F04LogDown) / q11EdgeS002G011082F04LogDown)) + ((q11EdgeS002G011082F04LogK : Rat) * L2.hi)) = N3.frac (517107596341366140997278252700363879538582219546921794932116842642888247009010984728522756395646241501197805463780663712088540849699559814736837951056367772649231447115427) (133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246086386364 : Int) * 133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 ≤ (517107596332666493771063248594744462347362623136842581934128493706423406106739524046311098720193872789816152906541091521166295457781641275634788669528495993770371028466013 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127888626419456762305246425978305301118469067927361308978531338373437191697544882152862149797500131328285851914889639630606720744407537396820789599939405068137185922777088 rfl
  have hInt115 : (517107596332666493771063248594744462347362623136842581934128493706423406106739524046311098720193872789816152906541091521166295457781641275634788669528495993770371028466013 : Int) * 1099511627776 < ((4246086386364 : Int)+1) * 133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6014870411141187544377572378352166689937644060422661233888062002086250994942887349722792943427328955829323155715459348803021252451943049308046451004594931862814077222911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) + ((q11EdgeS002G011082F04LogK : Rat) * L2.lo))) = N3.frac (4246086386364) 1099511627776 := root129_rdn_cert (4246086386364 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246086386437 : Int)-1) * 133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 < (517107596341366140997278252700363879538582219546921794932116842642888247009010984728522756395646241501197805463780663712088540849699559814736837951056367772649231447115427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52200137389026836656446968969263922429147301326102006299470134785107588366148656466664511456895332063348279674103194629690984480387056185626181840079960293251200531300351 rfl
  have hInt119 : (517107596341366140997278252700363879538582219546921794932116842642888247009010984728522756395646241501197805463780663712088540849699559814736837951056367772649231447115427 : Int) * 1099511627776 ≤ (4246086386437 : Int) * 133903496830597949849623998356657467808406711987783970212419400375523442692487769502584942740927460284115175070605098979409741996859480446128836050944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81703359441571113193177029387393545379259410661681963912949265590415854326339113035920431284032128220766895396501904349718757516472424260502654210864039706748799468699648 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) + ((q11EdgeS002G011082F04LogUp - q11EdgeS002G011082F04LogDown) / q11EdgeS002G011082F04LogDown)) + ((q11EdgeS002G011082F04LogK : Rat) * L2.hi))) = N3.frac (4246086386437) 1099511627776 := root129_rup_cert (4246086386437 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082F04LogPositive.lo = N3.frac (1061521596591) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G011082F04LogPositive.hi = N3.frac (4246086386437) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246086386364 : Int) * 274877906944 = (1061521596591 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) + ((q11EdgeS002G011082F04LogK : Rat) * L2.lo))) = q11EdgeS002G011082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246086386437 : Int) * 1099511627776 = (4246086386437 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082F04LogY * q11EdgeS002G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F04LogY) * q11EdgeS002G011082F04LogP6) / ((1 : Rat) - (q11EdgeS002G011082F04LogY ^ 2))))) + ((q11EdgeS002G011082F04LogUp - q11EdgeS002G011082F04LogDown) / q11EdgeS002G011082F04LogDown)) + ((q11EdgeS002G011082F04LogK : Rat) * L2.hi))) = q11EdgeS002G011082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082F04LogValue : QI := ⟨((1061521596591 : Rat) / 274877906944), ((4246086386437 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082F04LogValue_exact : logI q11EdgeS002G011082F04LogArgument = q11EdgeS002G011082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082F04LogArgument q11EdgeS002G011082F04LogK q11EdgeS002G011082F04LogPositive q11EdgeS002G011082F04LogValue q11EdgeS002G011082F04LogK_exact q11EdgeS002G011082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F04LogArgument = N3.frac (293100766722547015708362524222750802363721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (293100766722547015708362524222750802363721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293100766722547015708362524222750802363720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F04LogPositive.lo = N3.frac (1061521596591) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G011082F04LogPositive.hi = N3.frac (4246086386437) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G011082F04LogValue.lo = N3.frac (1061521596591) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G011082F04LogValue.hi = N3.frac (4246086386437) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1061521596591 : Int) * 274877906944 = (1061521596591 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G011082F04LogPositive.lo = q11EdgeS002G011082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4246086386437 : Int) * 1099511627776 = (4246086386437 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G011082F04LogPositive.hi = q11EdgeS002G011082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082F04AtanMagnitude : Rat := ((541241725345298380061 : Rat) / 12576226293750000000)
def q11EdgeS002G011082F04AtanReduced : Rat := ((12576226293750000000 : Rat) / 541241725345298380061)
def q11EdgeS002G011082F04AtanRatio : Rat := ((12576226293750000000 : Rat) / 541241725345298380061)
def q11EdgeS002G011082F04AtanDown : Rat := ((6387029305 : Rat) / 274877906944)
def q11EdgeS002G011082F04AtanUp : Rat := ((25548117221 : Rat) / 1099511627776)
def q11EdgeS002G011082F04AtanIndex : Nat := 0
theorem q11EdgeS002G011082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082F04AtanArgument = q11EdgeS002G011082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082F04AtanArgument = N3.frac (541241725345298380061) (12576226293750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (0 : Int) * 12576226293750000000 ≤ (541241725345298380061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541241725345298380061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082F04AtanMagnitude = N3.frac (541241725345298380061) (12576226293750000000) := rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541241725345298380061 : Int) * 12576226293750000000 = (541241725345298380061 : Int) * 12576226293750000000 := rfl
  have hBridge11 : q11EdgeS002G011082F04AtanArgument = q11EdgeS002G011082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082F04AtanMagnitude = q11EdgeS002G011082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G011082F04AtanMagnitude = N3.frac (541241725345298380061) (12576226293750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (1 : Int) * 12576226293750000000 < (541241725345298380061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528665499051548380060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12576226293750000000 * (541241725345298380061 : Int) = (12576226293750000000 : Int) * 1 * (541241725345298380061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082F04AtanMagnitude) = N3.frac (12576226293750000000) (541241725345298380061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082F04AtanReduced = N3.frac (12576226293750000000) (541241725345298380061) := rfl
  have hInt14 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12576226293750000000 : Int) * 541241725345298380061 = (12576226293750000000 : Int) * 541241725345298380061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082F04AtanMagnitude) = q11EdgeS002G011082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082F04AtanIndex_exact : atIdx q11EdgeS002G011082F04AtanReduced = q11EdgeS002G011082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G011082F04AtanReduced = N3.frac (12576226293750000000) (541241725345298380061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (541241725345298380061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541241725345298380060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12576226293750000000 : Int) * 8 < (1 : Int) * 541241725345298380061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440631914995298380060 rfl
  have hBridge13 : q11EdgeS002G011082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082F04AtanIndex]
theorem q11EdgeS002G011082F04AtanRatio_exact : (q11EdgeS002G011082F04AtanReduced - (q11EdgeS002G011082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082F04AtanReduced * ((q11EdgeS002G011082F04AtanIndex : Rat) / 4)) = q11EdgeS002G011082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G011082F04AtanReduced = N3.frac (12576226293750000000) (541241725345298380061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12576226293750000000 : Int) * 1 - (0 : Int) * 541241725345298380061) * (541241725345298380061 : Int) = (12576226293750000000 : Int) * 541241725345298380061 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082F04AtanReduced - ((q11EdgeS002G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12576226293750000000) (541241725345298380061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12576226293750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 541241725345298380061 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082F04AtanReduced * ((q11EdgeS002G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082F04AtanReduced * ((q11EdgeS002G011082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12576226293750000000 : Int) * 1 * (541241725345298380061 : Int) = (12576226293750000000 : Int) * 541241725345298380061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F04AtanReduced - ((q11EdgeS002G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F04AtanReduced * ((q11EdgeS002G011082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12576226293750000000) (541241725345298380061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082F04AtanRatio = N3.frac (12576226293750000000) (541241725345298380061) := rfl
  have hInt35 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (541241725345298380061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12576226293750000000 : Int) * 541241725345298380061 = (12576226293750000000 : Int) * 541241725345298380061 := rfl
  have hBridge38 : ((q11EdgeS002G011082F04AtanReduced - ((q11EdgeS002G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F04AtanReduced * ((q11EdgeS002G011082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082F04AtanDown_exact : rdn q11EdgeS002G011082F04AtanRatio = q11EdgeS002G011082F04AtanDown := by
  have hBridge1 : q11EdgeS002G011082F04AtanRatio = N3.frac (12576226293750000000) (541241725345298380061) := rfl
  have hInt2 : 0 < (541241725345298380061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25548117220 : Int) * 541241725345298380061 ≤ (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43666045525461249580 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 < ((25548117220 : Int)+1) * 541241725345298380061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497575679819837130480 rfl
  have hBridge5 : (rdn q11EdgeS002G011082F04AtanRatio) = N3.frac (25548117220) 1099511627776 := root129_rdn_cert (25548117220 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25548117220 : Int) * 274877906944 = (6387029305 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082F04AtanRatio) = q11EdgeS002G011082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082F04AtanUp_exact : rup q11EdgeS002G011082F04AtanRatio = q11EdgeS002G011082F04AtanUp := by
  have hBridge1 : q11EdgeS002G011082F04AtanRatio = N3.frac (12576226293750000000) (541241725345298380061) := rfl
  have hInt2 : 0 < (541241725345298380061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25548117221 : Int)-1) * 541241725345298380061 < (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43666045525461249579 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 ≤ (25548117221 : Int) * 541241725345298380061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 497575679819837130481 rfl
  have hBridge5 : (rup q11EdgeS002G011082F04AtanRatio) = N3.frac (25548117221) 1099511627776 := root129_rup_cert (25548117221 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F04AtanUp = N3.frac (25548117221) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25548117221 : Int) * 1099511627776 = (25548117221 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082F04AtanRatio) = q11EdgeS002G011082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082F04AtanH0 : Rat := ((1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193 : Rat) / (693 * 2 ^ 380))
def q11EdgeS002G011082F04AtanH1 : Rat := ((7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231 : Rat) / (693 * 2 ^ 304))
def q11EdgeS002G011082F04AtanH2 : Rat := ((298816654807102746605569984189116742079706260529604245113956909697562133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G011082F04AtanH3 : Rat := ((564952852642863298200836167778647705940114739679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G011082F04AtanH4 : Rat := ((830769353694971198563271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G011082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F04AtanP1 : Rat := ((40794143342928783025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G011082F04AtanP2 : Rat := ((1664162131083420744675795377007528150625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G011082F04AtanP3 : Rat := ((67888068521290905156198885974093772264234484332260143140625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G011082F04AtanP4 : Rat := ((2769435598532112449465516098083857143113334339186910237779525994301832687890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G011082F04AtanP5 : Rat := ((112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G011082F04AtanP6 : Rat := ((4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G011082F04AtanH6_exact : hsum (-q11EdgeS002G011082F04AtanDown ^ 2) 6 0 = q11EdgeS002G011082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge8 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (-40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082F04AtanH5_exact : hsum (-q11EdgeS002G011082F04AtanDown ^ 2) 5 1 = q11EdgeS002G011082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge8 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (-40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-40794143342928783025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH6)) = q11EdgeS002G011082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F04AtanDown ^ 2) 5 0 q11EdgeS002G011082F04AtanH6 q11EdgeS002G011082F04AtanH5 q11EdgeS002G011082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_12434014be2d007b : q11EdgeS002G011082F04AtanH4 = N3.frac (830769353694971198563271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanH4_exact : hsum (-q11EdgeS002G011082F04AtanDown ^ 2) 4 2 = q11EdgeS002G011082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge8 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (-40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F04AtanH4 = N3.frac (830769353694971198563271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_12434014be2d007b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-40794143342928783025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-40794143342928783025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH5) = N3.frac (-40794143342928783025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-40794143342928783025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830769353694971198563271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH5)) = N3.frac (830769353694971198563271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830769353694971198563271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830769353694971198563271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH5)) = q11EdgeS002G011082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F04AtanDown ^ 2) 4 1 q11EdgeS002G011082F04AtanH5 q11EdgeS002G011082F04AtanH4 q11EdgeS002G011082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_140752253ed27b67 : q11EdgeS002G011082F04AtanH3 = N3.frac (564952852642863298200836167778647705940114739679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanH3_exact : hsum (-q11EdgeS002G011082F04AtanDown ^ 2) 3 3 = q11EdgeS002G011082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge8 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (-40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F04AtanH3 = N3.frac (564952852642863298200836167778647705940114739679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_140752253ed27b67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F04AtanH4 = N3.frac (830769353694971198563271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_12434014be2d007b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-40794143342928783025 : Int) * (830769353694971198563271 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-33890524099544956892153731907481152493274775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH4) = N3.frac (-33890524099544956892153731907481152493274775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-33890524099544956892153731907481152493274775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564952852642863298200836167778647705940114739679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH4)) = N3.frac (564952852642863298200836167778647705940114739679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564952852642863298200836167778647705940114739679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564952852642863298200836167778647705940114739679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH4)) = q11EdgeS002G011082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F04AtanDown ^ 2) 3 2 q11EdgeS002G011082F04AtanH4 q11EdgeS002G011082F04AtanH3 q11EdgeS002G011082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e0bbca7a1e5e843a : q11EdgeS002G011082F04AtanH2 = N3.frac (298816654807102746605569984189116742079706260529604245113956909697562133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanH2_exact : hsum (-q11EdgeS002G011082F04AtanDown ^ 2) 2 4 = q11EdgeS002G011082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge8 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (-40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F04AtanH2 = N3.frac (298816654807102746605569984189116742079706260529604245113956909697562133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e0bbca7a1e5e843a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F04AtanH3 = N3.frac (564952852642863298200836167778647705940114739679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_140752253ed27b67
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-40794143342928783025 : Int) * (564952852642863298200836167778647705940114739679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-23046767652709487539575819151384565916479365505124511303984149148975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH3) = N3.frac (-23046767652709487539575819151384565916479365505124511303984149148975) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-23046767652709487539575819151384565916479365505124511303984149148975 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298816654807102746605569984189116742079706260529604245113956909697562133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH3)) = N3.frac (298816654807102746605569984189116742079706260529604245113956909697562133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298816654807102746605569984189116742079706260529604245113956909697562133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298816654807102746605569984189116742079706260529604245113956909697562133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH3)) = q11EdgeS002G011082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F04AtanDown ^ 2) 2 3 q11EdgeS002G011082F04AtanH3 q11EdgeS002G011082F04AtanH2 q11EdgeS002G011082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f070eb166d75bcec : q11EdgeS002G011082F04AtanH1 = N3.frac (7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanH1_exact : hsum (-q11EdgeS002G011082F04AtanDown ^ 2) 1 5 = q11EdgeS002G011082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge8 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (-40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F04AtanH1 = N3.frac (7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f070eb166d75bcec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F04AtanH2 = N3.frac (298816654807102746605569984189116742079706260529604245113956909697562133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e0bbca7a1e5e843a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-40794143342928783025 : Int) * (298816654807102746605569984189116742079706260529604245113956909697562133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-2437993889891083728264329510220326356907190080217281356295317046368696377972364415802638465 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH2) = N3.frac (-2437993889891083728264329510220326356907190080217281356295317046368696377972364415802638465) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-2437993889891083728264329510220326356907190080217281356295317046368696377972364415802638465 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH2)) = N3.frac (7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH2)) = q11EdgeS002G011082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F04AtanDown ^ 2) 1 4 q11EdgeS002G011082F04AtanH2 q11EdgeS002G011082F04AtanH1 q11EdgeS002G011082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c8e12cd10b9f919 : q11EdgeS002G011082F04AtanH0 = N3.frac (1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanH0_exact : hsum (-q11EdgeS002G011082F04AtanDown ^ 2) 0 6 = q11EdgeS002G011082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge8 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (-40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F04AtanH0 = N3.frac (1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8c8e12cd10b9f919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F04AtanH1 = N3.frac (7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f070eb166d75bcec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-40794143342928783025 : Int) * (7526446974642369491119910934850841356889319992909083100994879783767424587547320101638034063231 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-307034956746513496395883681015708507218046041378886326808982065459584688369659458939061547869166786390302729453775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH1) = N3.frac (-307034956746513496395883681015708507218046041378886326808982065459584688369659458939061547869166786390302729453775) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-307034956746513496395883681015708507218046041378886326808982065459584688369659458939061547869166786390302729453775 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH1)) = N3.frac (1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F04AtanDown ^ 2)) * q11EdgeS002G011082F04AtanH1)) = q11EdgeS002G011082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F04AtanDown ^ 2) 0 5 q11EdgeS002G011082F04AtanH1 q11EdgeS002G011082F04AtanH0 q11EdgeS002G011082F04AtanH1_exact hBridge33
theorem q11EdgeS002G011082F04AtanP0_exact : (q11EdgeS002G011082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04fb4b2cbb64b749 : q11EdgeS002G011082F04AtanP1 = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanP1_exact : (q11EdgeS002G011082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G011082F04AtanP1 = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_04fb4b2cbb64b749
  have hBridge2 : q11EdgeS002G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge10 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (40794143342928783025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F04AtanP0 * (q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40794143342928783025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (40794143342928783025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F04AtanP0 * (q11EdgeS002G011082F04AtanDown ^ 2)) = q11EdgeS002G011082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04AtanDown ^ 2) 0 q11EdgeS002G011082F04AtanP0 q11EdgeS002G011082F04AtanP1 q11EdgeS002G011082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3e579563239e5415 : q11EdgeS002G011082F04AtanP2 = N3.frac (1664162131083420744675795377007528150625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanP2_exact : (q11EdgeS002G011082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G011082F04AtanP2 = N3.frac (1664162131083420744675795377007528150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3e579563239e5415
  have hBridge2 : q11EdgeS002G011082F04AtanP1 = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_04fb4b2cbb64b749
  have hBridge3 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge10 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40794143342928783025 : Int) * (40794143342928783025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1664162131083420744675795377007528150625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F04AtanP1 * (q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (1664162131083420744675795377007528150625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1664162131083420744675795377007528150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1664162131083420744675795377007528150625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F04AtanP1 * (q11EdgeS002G011082F04AtanDown ^ 2)) = q11EdgeS002G011082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04AtanDown ^ 2) 1 q11EdgeS002G011082F04AtanP1 q11EdgeS002G011082F04AtanP2 q11EdgeS002G011082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4151f00ca5274f05 : q11EdgeS002G011082F04AtanP3 = N3.frac (67888068521290905156198885974093772264234484332260143140625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanP3_exact : (q11EdgeS002G011082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G011082F04AtanP3 = N3.frac (67888068521290905156198885974093772264234484332260143140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4151f00ca5274f05
  have hBridge2 : q11EdgeS002G011082F04AtanP2 = N3.frac (1664162131083420744675795377007528150625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3e579563239e5415
  have hBridge3 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge10 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1664162131083420744675795377007528150625 : Int) * (40794143342928783025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (67888068521290905156198885974093772264234484332260143140625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F04AtanP2 * (q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (67888068521290905156198885974093772264234484332260143140625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (67888068521290905156198885974093772264234484332260143140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (67888068521290905156198885974093772264234484332260143140625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F04AtanP2 * (q11EdgeS002G011082F04AtanDown ^ 2)) = q11EdgeS002G011082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04AtanDown ^ 2) 2 q11EdgeS002G011082F04AtanP2 q11EdgeS002G011082F04AtanP3 q11EdgeS002G011082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b16cd33181e19c24 : q11EdgeS002G011082F04AtanP4 = N3.frac (2769435598532112449465516098083857143113334339186910237779525994301832687890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanP4_exact : (q11EdgeS002G011082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G011082F04AtanP4 = N3.frac (2769435598532112449465516098083857143113334339186910237779525994301832687890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b16cd33181e19c24
  have hBridge2 : q11EdgeS002G011082F04AtanP3 = N3.frac (67888068521290905156198885974093772264234484332260143140625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4151f00ca5274f05
  have hBridge3 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge10 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (67888068521290905156198885974093772264234484332260143140625 : Int) * (40794143342928783025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2769435598532112449465516098083857143113334339186910237779525994301832687890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F04AtanP3 * (q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (2769435598532112449465516098083857143113334339186910237779525994301832687890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2769435598532112449465516098083857143113334339186910237779525994301832687890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2769435598532112449465516098083857143113334339186910237779525994301832687890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F04AtanP3 * (q11EdgeS002G011082F04AtanDown ^ 2)) = q11EdgeS002G011082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04AtanDown ^ 2) 3 q11EdgeS002G011082F04AtanP3 q11EdgeS002G011082F04AtanP4 q11EdgeS002G011082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0814149d7a972e52 : q11EdgeS002G011082F04AtanP5 = N3.frac (112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanP5_exact : (q11EdgeS002G011082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G011082F04AtanP5 = N3.frac (112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0814149d7a972e52
  have hBridge2 : q11EdgeS002G011082F04AtanP4 = N3.frac (2769435598532112449465516098083857143113334339186910237779525994301832687890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b16cd33181e19c24
  have hBridge3 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge10 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2769435598532112449465516098083857143113334339186910237779525994301832687890625 : Int) * (40794143342928783025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F04AtanP4 * (q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F04AtanP4 * (q11EdgeS002G011082F04AtanDown ^ 2)) = q11EdgeS002G011082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04AtanDown ^ 2) 4 q11EdgeS002G011082F04AtanP4 q11EdgeS002G011082F04AtanP5 q11EdgeS002G011082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a1849f5c5ad08904 : q11EdgeS002G011082F04AtanP6 = N3.frac (4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanP6_exact : (q11EdgeS002G011082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G011082F04AtanP6 = N3.frac (4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a1849f5c5ad08904
  have hBridge2 : q11EdgeS002G011082F04AtanP5 = N3.frac (112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0814149d7a972e52
  have hBridge3 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6387029305 : Int) * (6387029305 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (40794143342928783025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F04AtanDown ^ 2) = (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanDown) := pow_two q11EdgeS002G011082F04AtanDown
  have hBridge10 : (q11EdgeS002G011082F04AtanDown ^ 2) = N3.frac (40794143342928783025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112976752785528764826306335951696141507180490725410324555451681735412375319165092794871685556640625 : Int) * (40794143342928783025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F04AtanP5 * (q11EdgeS002G011082F04AtanDown ^ 2)) = N3.frac (4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F04AtanP5 * (q11EdgeS002G011082F04AtanDown ^ 2)) = q11EdgeS002G011082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F04AtanDown ^ 2) 5 q11EdgeS002G011082F04AtanP5 q11EdgeS002G011082F04AtanP6 q11EdgeS002G011082F04AtanP5_exact hBridge19
def q11EdgeS002G011082F04AtanSeries : QI := ⟨((10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Rat) / (9009 * 2 ^ 494)), ((10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G011082F04AtanShifted : QI := ⟨((10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Rat) / (9009 * 2 ^ 494)), ((10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS002G011082F04AtanPositive : QI := ⟨((68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G011082F04AtanValue : QI := ⟨((1701565305329 : Rat) / 1099511627776), ((1701565305331 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_09687101319649a4 : q11EdgeS002G011082F04AtanSeries.lo = N3.frac (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf633411b12fbd9e : q11EdgeS002G011082F04AtanSeries.hi = N3.frac (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanSeries_exact : atser q11EdgeS002G011082F04AtanRatio = q11EdgeS002G011082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082F04AtanRatio q11EdgeS002G011082F04AtanDown q11EdgeS002G011082F04AtanUp q11EdgeS002G011082F04AtanH0 q11EdgeS002G011082F04AtanP6 q11EdgeS002G011082F04AtanSeries
    q11EdgeS002G011082F04AtanDown_exact q11EdgeS002G011082F04AtanUp_exact q11EdgeS002G011082F04AtanH0_exact q11EdgeS002G011082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F04AtanDown = N3.frac (6387029305) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G011082F04AtanUp = N3.frac (25548117221) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082F04AtanH0 = N3.frac (1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8c8e12cd10b9f919
  have hBridge7 : q11EdgeS002G011082F04AtanP6 = N3.frac (4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_a1849f5c5ad08904
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (6387029305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6387029305 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (6387029305 : Int) * (1706292358424589367385440040656454564425298161110655772478701476005933239539603275147941345616833741906046772100710193 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (10898139296155415922082216769993166740385389838376369766588878815596649954813030826443879584875850410866727290107892414003205865 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanH0) = N3.frac (10898139296155415922082216769993166740385389838376369766588878815596649954813030826443879584875850410866727290107892414003205865) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6387029305 : Int) * (4608789847551489105795368983636190782954119457108157497078769377876219949454277350808096438455175344828614238525390625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (29436475816897843415103267031772415989298855443020492488397551909832035479790088197209077383679333856333839344001929908447265625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanP6) = N3.frac (29436475816897843415103267031772415989298855443020492488397551909832035479790088197209077383679333856333839344001929908447265625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29436475816897843415103267031772415989298855443020492488397551909832035479790088197209077383679333856333839344001929908447265625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (29436475816897843415103267031772415989298855443020492488397551909832035479790088197209077383679333856333839344001929908447265625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanP6) / (13 : Rat)) = N3.frac (29436475816897843415103267031772415989298855443020492488397551909832035479790088197209077383679333856333839344001929908447265625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((10898139296155415922082216769993166740385389838376369766588878815596649954813030826443879584875850410866727290107892414003205865 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (29436475816897843415103267031772415989298855443020492488397551909832035479790088197209077383679333856333839344001929908447265625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanH0) - ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanP6) / (13 : Rat))) = N3.frac (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((10898139296155415922082216769993166740385389838376369766588878815596649954813030826443879584875850410866727290107892414003205865 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (29436475816897843415103267031772415989298855443020492488397551909832035479790088197209077383679333856333839344001929908447265625 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10704721609464255836403638931142594934074161290029087305362046621077691770520252718373409614217097289380297233224739935263670050425706274464331104702445 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanH0) + ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanP6) / (13 : Rat))) = N3.frac (10704721609464255836403638931142594934074161290029087305362046621077691770520252718373409614217097289380297233224739935263670050425706274464331104702445) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25548117221 : Int) * 274877906944 - (6387029305 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G011082F04AtanUp - q11EdgeS002G011082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((10704721609464255836403638931142594934074161290029087305362046621077691770520252718373409614217097289380297233224739935263670050425706274464331104702445 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanH0) + ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F04AtanUp - q11EdgeS002G011082F04AtanDown)) = N3.frac (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082F04AtanSeries.lo = N3.frac (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09687101319649a4
  have hBridge52 : q11EdgeS002G011082F04AtanSeries.hi = N3.frac (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cf633411b12fbd9e
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanH0) - ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanP6) / (13 : Rat))) = q11EdgeS002G011082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanH0) + ((q11EdgeS002G011082F04AtanDown * q11EdgeS002G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F04AtanUp - q11EdgeS002G011082F04AtanDown)) = q11EdgeS002G011082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3472e8ab9fbf722f : q11EdgeS002G011082F04AtanShifted.lo = N3.frac (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c41b749ffcd269a0 : q11EdgeS002G011082F04AtanShifted.hi = N3.frac (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanShifted_exact : atanS q11EdgeS002G011082F04AtanReduced = q11EdgeS002G011082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082F04AtanReduced q11EdgeS002G011082F04AtanRatio q11EdgeS002G011082F04AtanIndex q11EdgeS002G011082F04AtanSeries q11EdgeS002G011082F04AtanShifted
    q11EdgeS002G011082F04AtanIndex_exact q11EdgeS002G011082F04AtanRatio_exact q11EdgeS002G011082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F04AtanSeries.lo = N3.frac (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_09687101319649a4
  have hBridge5 : q11EdgeS002G011082F04AtanSeries.hi = N3.frac (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cf633411b12fbd9e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082F04AtanSeries.lo) = N3.frac (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082F04AtanSeries.hi) = N3.frac (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082F04AtanShifted.lo = N3.frac (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3472e8ab9fbf722f
  have hBridge17 : q11EdgeS002G011082F04AtanShifted.hi = N3.frac (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c41b749ffcd269a0
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082F04AtanSeries.lo) = q11EdgeS002G011082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082F04AtanSeries.hi) = q11EdgeS002G011082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fec4e545857f27d4 : q11EdgeS002G011082F04AtanPositive.lo = N3.frac (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_609baf46831dd589 : q11EdgeS002G011082F04AtanPositive.hi = N3.frac (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F04AtanPositive_exact : atanP q11EdgeS002G011082F04AtanMagnitude = q11EdgeS002G011082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082F04AtanMagnitude q11EdgeS002G011082F04AtanReduced q11EdgeS002G011082F04AtanShifted q11EdgeS002G011082F04AtanPositive
    q11EdgeS002G011082F04AtanReduced_exact q11EdgeS002G011082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F04AtanMagnitude = N3.frac (541241725345298380061) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (1 : Int) * 12576226293750000000 < (541241725345298380061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528665499051548380060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082F04AtanShifted.lo = N3.frac (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3472e8ab9fbf722f
  have hBridge24 : q11EdgeS002G011082F04AtanShifted.hi = N3.frac (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c41b749ffcd269a0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (10704721609883333600703102769667961857930995392428572426541697719002552263603028996556680135256819220636636174801502146921324578233911920932951228600301 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F04AtanShifted.hi) = N3.frac (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (10704721609464255836362839975660374523100828161923050736800878407433665367931333711426382413042108227138965451970960378538791349094919599611223194546195 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F04AtanShifted.lo) = N3.frac (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082F04AtanPositive.lo = N3.frac (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fec4e545857f27d4
  have hBridge46 : q11EdgeS002G011082F04AtanPositive.hi = N3.frac (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_609baf46831dd589
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F04AtanShifted.hi) = q11EdgeS002G011082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F04AtanShifted.lo) = q11EdgeS002G011082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082F04AtanValue_exact : atanI q11EdgeS002G011082F04AtanArgument = q11EdgeS002G011082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082F04AtanArgument q11EdgeS002G011082F04AtanMagnitude q11EdgeS002G011082F04AtanPositive q11EdgeS002G011082F04AtanValue
    q11EdgeS002G011082F04AtanMagnitude_exact q11EdgeS002G011082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F04AtanArgument = N3.frac (541241725345298380061) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (0 : Int) * 12576226293750000000 ≤ (541241725345298380061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541241725345298380061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F04AtanPositive.lo = N3.frac (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fec4e545857f27d4
  have hBridge10 : q11EdgeS002G011082F04AtanPositive.hi = N3.frac (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_609baf46831dd589
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701565305329 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20480080692310855847963649736360936393780484400341506053166705856107207165517678238995927274192032722600038071489152405553474224247264746593793289371384978296052645888 rfl
  have hInt13 : (68005388638210982843489853558647703163253190998358166933770322798682855015246286167856431553875413943607522453082218842830499496925613027624038853238240814636602758563 : Int) * 1099511627776 < ((1701565305329 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23463407885496603546593865018649431181983766642265876912599145783369314701712428747978819104712653477679463213624523009548230170900716757038032016228615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G011082F04AtanPositive.lo) = N3.frac (1701565305329) 1099511627776 := root129_rdn_cert (1701565305329 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701565305331 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20480080938170819684041839242163094625144960016824271487600312648038170921345021982787629795084875212967619278842787339020676725607450207099446586666226466087675887615 rfl
  have hInt17 : (68005388638250949213752396966846607111267979078582491088557104879965617624318708192351182949280930074693525976506449397434052043056361794229894058149133348192359541341 : Int) * 1099511627776 ≤ (1701565305331 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23463407639636639710515675512847272950619291025783111478165538991438350945885085004187116583819810987311882006270888076081027669540531296532378718933773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G011082F04AtanPositive.hi) = N3.frac (1701565305331) 1099511627776 := root129_rup_cert (1701565305331 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082F04AtanValue.lo = N3.frac (1701565305329) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G011082F04AtanValue.hi = N3.frac (1701565305331) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701565305329 : Int) * 1099511627776 = (1701565305329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082F04AtanPositive.lo) = q11EdgeS002G011082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701565305331 : Int) * 1099511627776 = (1701565305331 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082F04AtanPositive.hi) = q11EdgeS002G011082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082F04 : EV := ⟨⟨((3664307673367 : Rat) / 549755813888), ((7328615346987 : Rat) / 1099511627776)⟩, ⟨((1061521596591 : Rat) / 549755813888), ((4246086386437 : Rat) / 2199023255552)⟩, ⟨((1701565305329 : Rat) / 1099511627776), ((1701565305331 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G011082F04AtU_exact : edge q11EdgeS002G011082F04U q11EdgeS002G011082Y = q11EdgeS002G011082F04 := by
  refine q11Edge082_exact q11EdgeS002G011082F04U q11EdgeS002G011082Y q11EdgeS002G011082F04LogArgument q11EdgeS002G011082F04AtanArgument q11EdgeS002G011082F04LogValue q11EdgeS002G011082F04AtanValue q11EdgeS002G011082F04
    q11EdgeS002G011082F04LogArgument_exact q11EdgeS002G011082F04AtanArgument_exact q11EdgeS002G011082F04LogValue_exact q11EdgeS002G011082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F04U = N3.frac (541241725345298380061) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (541241725345298380061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 541241725345298380061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082F04LogValue.lo = N3.frac (1061521596591) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G011082F04LogValue.hi = N3.frac (4246086386437) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1061521596591 : Int) * (549755813888 : Int) = (1061521596591 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.lo) = N3.frac (1061521596591) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4246086386437 : Int) * (2199023255552 : Int) = (4246086386437 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.hi) = N3.frac (4246086386437) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082F04AtanValue.lo = N3.frac (1701565305329) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G011082F04AtanValue.hi = N3.frac (1701565305331) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1061521596591 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511765782703 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.lo) - (1 : Rat)) = N3.frac (511765782703) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43161904303143562638430044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (541241725345298380061 : Int) * (511765782703 : Int) * (43161904303143562638430044160000 : Int) = (276988995202858778412995633884883 : Int) * 78511046564278445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.lo) - (1 : Rat))) = N3.frac (276988995202858778412995633884883) (43161904303143562638430044160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (1701565305329 : Int) * (1079047607578589065960751104 : Int) = (267490879167641459929921875 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082F04AtanValue.lo) = N3.frac (267490879167641459929921875) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43161904303143562638430044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43161904303143562638430044160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((276988995202858778412995633884883 : Int) * 1079047607578589065960751104 + (267490879167641459929921875 : Int) * 43161904303143562638430044160000) * (43161904303143562638430044160000 : Int) = (287688630369564436810192508884883 : Int) * 43161904303143562638430044160000 * 1079047607578589065960751104 := rfl
  have hBridge57 : ((q11EdgeS002G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F04AtanValue.lo)) = N3.frac (287688630369564436810192508884883) (43161904303143562638430044160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4246086386437 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2047063130885 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.hi) - (1 : Rat)) = N3.frac (2047063130885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34529523442514850110744035328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (541241725345298380061 : Int) * (2047063130885 : Int) * (34529523442514850110744035328000 : Int) = (221591196170189151920437863456797 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.hi) - (1 : Rat))) = N3.frac (221591196170189151920437863456797) (34529523442514850110744035328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (1701565305331 : Int) * (1079047607578589065960751104 : Int) = (267490879167955865587265625 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082F04AtanValue.hi) = N3.frac (267490879167955865587265625) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34529523442514850110744035328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34529523442514850110744035328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((221591196170189151920437863456797 : Int) * 1079047607578589065960751104 + (267490879167955865587265625 : Int) * 34529523442514850110744035328000) * (34529523442514850110744035328000 : Int) = (230150904303563739619230363456797 : Int) * 34529523442514850110744035328000 * 1079047607578589065960751104 := rfl
  have hBridge77 : ((q11EdgeS002G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F04AtanValue.hi)) = N3.frac (230150904303563739619230363456797) (34529523442514850110744035328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43161904303143562638430044160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7328615346734 : Int) * 43161904303143562638430044160000 ≤ (287688630369564436810192508884883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5595413677412636897718155870208 rfl
  have hInt80 : (287688630369564436810192508884883 : Int) * 1099511627776 < ((7328615346734 : Int)+1) * 43161904303143562638430044160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37566490625730925740711888289791 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F04AtanValue.lo))) = N3.frac (7328615346734) 1099511627776 := root129_rdn_cert (7328615346734 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34529523442514850110744035328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7328615346987 : Int)-1) * 34529523442514850110744035328000 < (230150904303563739619230363456797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2581517701620364766413399785471 rfl
  have hInt84 : (230150904303563739619230363456797 : Int) * 1099511627776 ≤ (7328615346987 : Int) * 34529523442514850110744035328000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31948005740894485344330635542528 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F04AtanValue.hi))) = N3.frac (7328615346987) 1099511627776 := root129_rup_cert (7328615346987 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082F04.g.lo = N3.frac (3664307673367) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7328615346734 : Int) * 549755813888 = (3664307673367 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F04AtanValue.lo))) = q11EdgeS002G011082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082F04.g.hi = N3.frac (7328615346987) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7328615346987 : Int) * 1099511627776 = (7328615346987 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F04AtanValue.hi))) = q11EdgeS002G011082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082F04.l.lo = N3.frac (1061521596591) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1061521596591 : Int) * 549755813888 = (1061521596591 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.lo) = q11EdgeS002G011082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082F04.l.hi = N3.frac (4246086386437) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4246086386437 : Int) * 2199023255552 = (4246086386437 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F04LogValue.hi) = q11EdgeS002G011082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082F04.a.lo = N3.frac (1701565305329) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1701565305329 : Int) * 1099511627776 = (1701565305329 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G011082F04AtanValue.lo = q11EdgeS002G011082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082F04.a.hi = N3.frac (1701565305331) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1701565305331 : Int) * 1099511627776 = (1701565305331 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G011082F04AtanValue.hi = q11EdgeS002G011082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082F04_exact : edge (q11EdgeS002G011082X + frequencyEdge 4) q11EdgeS002G011082Y = q11EdgeS002G011082F04 := by
  rw [q11EdgeS002G011082F04U_exact]
  exact q11EdgeS002G011082F04AtU_exact

end Li2Lean.P0.Q11Data
end
