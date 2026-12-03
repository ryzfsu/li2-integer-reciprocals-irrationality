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
def q11EdgeS002G011082F01U : Rat := ((305708585652463045061 : Rat) / 78511046564278445000)
def q11EdgeS002G011082F01LogArgument : Rat := ((93615900809420942827776185040272516493721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082F01AtanArgument : Rat := ((305708585652463045061 : Rat) / 12576226293750000000)
theorem q11EdgeS002G011082F01U_exact : q11EdgeS002G011082X + frequencyEdge 1 = q11EdgeS002G011082F01U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 2 + (3 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (305708585652463045061 : Int) * 78511046564278445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G011082X + frequencyEdge 1) = N3.frac (305708585652463045061) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082F01U = N3.frac (305708585652463045061) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (305708585652463045061 : Int) * 78511046564278445000 = (305708585652463045061 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X + frequencyEdge 1) = q11EdgeS002G011082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082F01LogArgument_exact : q11EdgeS002G011082F01U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082F01LogArgument := by
  have hBridge1 : q11EdgeS002G011082F01U = N3.frac (305708585652463045061) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (305708585652463045061 : Int) * (305708585652463045061 : Int) * (6163984432618298222817103491618025000000 : Int) = (93457739341629333966487122540272516493721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082F01U * q11EdgeS002G011082F01U) = N3.frac (93457739341629333966487122540272516493721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01U ^ 2) = (q11EdgeS002G011082F01U * q11EdgeS002G011082F01U) := pow_two q11EdgeS002G011082F01U
  have hBridge8 : (q11EdgeS002G011082F01U ^ 2) = N3.frac (93457739341629333966487122540272516493721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((93457739341629333966487122540272516493721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (93615900809420942827776185040272516493721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082F01U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (93615900809420942827776185040272516493721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082F01LogArgument = N3.frac (93615900809420942827776185040272516493721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93615900809420942827776185040272516493721 : Int) * 6163984432618298222817103491618025000000 = (93615900809420942827776185040272516493721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082F01U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082F01AtanArgument_exact : q11EdgeS002G011082F01U / q11EdgeS002G011082Y = q11EdgeS002G011082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G011082F01U = N3.frac (305708585652463045061) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (305708585652463045061 : Int) * 15702209312855689 * (12576226293750000000 : Int) = (305708585652463045061 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082F01U / q11EdgeS002G011082Y) = N3.frac (305708585652463045061) (12576226293750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082F01AtanArgument = N3.frac (305708585652463045061) (12576226293750000000) := rfl
  have hInt10 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (305708585652463045061 : Int) * 12576226293750000000 = (305708585652463045061 : Int) * 12576226293750000000 := rfl
  have hBridge13 : (q11EdgeS002G011082F01U / q11EdgeS002G011082Y) = q11EdgeS002G011082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082F01LogK : Int := 4
def q11EdgeS002G011082F01LogDown : Rat := ((32615042815 : Rat) / 34359738368)
def q11EdgeS002G011082F01LogUp : Rat := ((1043681370081 : Rat) / 1099511627776)
def q11EdgeS002G011082F01LogY : Rat := ((-1744695553 : Rat) / 66974781183)
theorem q11EdgeS002G011082F01LogK_exact : logRed q11EdgeS002G011082F01LogArgument = q11EdgeS002G011082F01LogK := by
  have hBridge1 : q11EdgeS002G011082F01LogArgument = N3.frac (93615900809420942827776185040272516493721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1320820207651074776525551933900936456681 : Int) * 93615900809420942827776185040272516493721 + (-20060039881382150438622600285361102424229 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082F01LogArgument.num = (93615900809420942827776185040272516493721 : Int) ∧ q11EdgeS002G011082F01LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (1320820207651074776525551933900936456681) (-20060039881382150438622600285361102424229) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 93615900809420942827776185040272516493721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (93615900809420942827776185040272516493721 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 93615900809420942827776185040272516493721 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (93615900809420942827776185040272516493721 : Int) * 1 * (98623750921892771565073655865888400000000 : Int) = (93615900809420942827776185040272516493721 : Int) * 6163984432618298222817103491618025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082F01LogArgument / pow2z (4 : Int)) = N3.frac (93615900809420942827776185040272516493721) (98623750921892771565073655865888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98623750921892771565073655865888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98623750921892771565073655865888399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (93615900809420942827776185040272516493721 : Int) * 3 ≤ (4 : Int) * 98623750921892771565073655865888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113647301259308257776966068342736050518837 rfl
  have hBridge42 : (q11EdgeS002G011082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98623750921892771565073655865888400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98623750921892771565073655865888399999999 rfl
  have hInt45 : (2 : Int) * 98623750921892771565073655865888400000000 ≤ (93615900809420942827776185040272516493721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83600200584477285353181243389040749481163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G011082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 132 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G011082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 93615900809420942827776185040272516493721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G011082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G011082F01LogDown_exact : rdn (q11EdgeS002G011082F01LogArgument / pow2z q11EdgeS002G011082F01LogK) = q11EdgeS002G011082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G011082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogArgument = N3.frac (93615900809420942827776185040272516493721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98623750921892771565073655865888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93615900809420942827776185040272516493721 : Int) * 1 * (98623750921892771565073655865888400000000 : Int) = (93615900809420942827776185040272516493721 : Int) * 6163984432618298222817103491618025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F01LogArgument / pow2z q11EdgeS002G011082F01LogK) = N3.frac (93615900809420942827776185040272516493721) (98623750921892771565073655865888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98623750921892771565073655865888400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1043681370080 : Int) * 98623750921892771565073655865888400000000 ≤ (93615900809420942827776185040272516493721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93265910668286609612580676267912793194496 rfl
  have hInt18 : (93615900809420942827776185040272516493721 : Int) * 1099511627776 < ((1043681370080 : Int)+1) * 98623750921892771565073655865888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5357840253606161952492979597975606805503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082F01LogArgument / pow2z q11EdgeS002G011082F01LogK)) = N3.frac (1043681370080) 1099511627776 := root129_rdn_cert (1043681370080 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F01LogDown = N3.frac (32615042815) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043681370080 : Int) * 34359738368 = (32615042815 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082F01LogArgument / pow2z q11EdgeS002G011082F01LogK)) = q11EdgeS002G011082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F01LogUp_exact : rup (q11EdgeS002G011082F01LogArgument / pow2z q11EdgeS002G011082F01LogK) = q11EdgeS002G011082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G011082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogArgument = N3.frac (93615900809420942827776185040272516493721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98623750921892771565073655865888400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93615900809420942827776185040272516493721 : Int) * 1 * (98623750921892771565073655865888400000000 : Int) = (93615900809420942827776185040272516493721 : Int) * 6163984432618298222817103491618025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F01LogArgument / pow2z q11EdgeS002G011082F01LogK) = N3.frac (93615900809420942827776185040272516493721) (98623750921892771565073655865888400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98623750921892771565073655865888400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1043681370081 : Int)-1) * 98623750921892771565073655865888400000000 < (93615900809420942827776185040272516493721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93265910668286609612580676267912793194495 rfl
  have hInt18 : (93615900809420942827776185040272516493721 : Int) * 1099511627776 ≤ (1043681370081 : Int) * 98623750921892771565073655865888400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5357840253606161952492979597975606805504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082F01LogArgument / pow2z q11EdgeS002G011082F01LogK)) = N3.frac (1043681370081) 1099511627776 := root129_rup_cert (1043681370081 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F01LogUp = N3.frac (1043681370081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1043681370081 : Int) * 1099511627776 = (1043681370081 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082F01LogArgument / pow2z q11EdgeS002G011082F01LogK)) = q11EdgeS002G011082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F01LogY_exact : logCoordinate q11EdgeS002G011082F01LogDown = q11EdgeS002G011082F01LogY := by
  have hBridge1 : q11EdgeS002G011082F01LogDown = N3.frac (32615042815) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((32615042815 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-1744695553 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082F01LogDown - (1 : Rat)) = N3.frac (-1744695553) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((32615042815 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (66974781183 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082F01LogDown + (1 : Rat)) = N3.frac (66974781183) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-1744695553 : Int) * 34359738368 * (66974781183 : Int) = (-1744695553 : Int) * 34359738368 * (66974781183 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082F01LogDown - (1 : Rat)) / (q11EdgeS002G011082F01LogDown + (1 : Rat))) = N3.frac (-1744695553) (66974781183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082F01LogDown = ((q11EdgeS002G011082F01LogDown - (1 : Rat)) / (q11EdgeS002G011082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082F01LogDown = N3.frac (-1744695553) (66974781183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt23 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-1744695553 : Int) * 66974781183 = (-1744695553 : Int) * 66974781183 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082F01LogDown = q11EdgeS002G011082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082F01LogH0 : Rat := ((233104563331773276763745553351755558129023681041458667306215916504798291301722713384484043597543829579388125956 : Rat) / 233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955)
def q11EdgeS002G011082F01LogH1 : Rat := ((17325489964767226050113828552808251799808694605397455192041781262734245308847841234352089 : Rat) / 51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595)
def q11EdgeS002G011082F01LogH2 : Rat := ((2317650049918005926491474439916837547828997946865252828005009787936 : Rat) / 11582632980230364119279969801870379846548110802456387868607054253355)
def q11EdgeS002G011082F01LogH3 : Rat := ((73815222435675827487627582925286870941584317 : Rat) / 516433830147953082333391338001127257649795439)
def q11EdgeS002G011082F01LogH4 : Rat := ((1828490004547109683580 : Rat) / 16447278153206013224793)
def q11EdgeS002G011082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F01LogP1 : Rat := ((3043962572657975809 : Rat) / 4485621314510730879489)
def q11EdgeS002G011082F01LogP2 : Rat := ((9265708143742562656187773661229204481 : Rat) / 20120798577192977233768493688355607440901121)
def q11EdgeS002G011082F01LogP3 : Rat := ((28204468798724568540637388180227445184154862884812400129 : Rat) / 90254282962834006124259504949639323479595668590569256119016007169)
def q11EdgeS002G011082F01LogP4 : Rat := ((85853347405017246149804926798149368451281241122208343122082484576110479361 : Rat) / 404846535383970937030242248516950915194412015466010658205959531693272740264692499056641)
def q11EdgeS002G011082F01LogP5 : Rat := ((261334376238275248008691575469136508333335813831280326163661812178749393065558791222931778049 : Rat) / 1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449)
def q11EdgeS002G011082F01LogP6 : Rat := ((795492060218227706397364219492959350926229965811639109456448964851126173529995987258736476182537818041599216641 : Rat) / 8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561)
theorem q11EdgeS002G011082F01LogH6_exact : hsum (q11EdgeS002G011082F01LogY ^ 2) 6 0 = q11EdgeS002G011082F01LogH6 := by
  have hBridge1 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt2 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge6 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge8 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082F01LogH5_exact : hsum (q11EdgeS002G011082F01LogY ^ 2) 5 1 = q11EdgeS002G011082F01LogH5 := by
  have hBridge1 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt2 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge6 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge8 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3043962572657975809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4485621314510730879489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH6)) = q11EdgeS002G011082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 5 0 q11EdgeS002G011082F01LogH6 q11EdgeS002G011082F01LogH5 q11EdgeS002G011082F01LogH6_exact hBridge32
theorem q11EdgeS002G011082F01LogH4_exact : hsum (q11EdgeS002G011082F01LogY ^ 2) 4 2 = q11EdgeS002G011082F01LogH4 := by
  have hBridge1 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt2 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge6 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge8 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogH4 = N3.frac (1828490004547109683580) (16447278153206013224793) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49341834459618039674379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3043962572657975809 : Int) * (1 : Int) * (49341834459618039674379 : Int) = (3043962572657975809 : Int) * 4485621314510730879489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH5) = N3.frac (3043962572657975809) (49341834459618039674379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49341834459618039674379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16447278153206013224793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49341834459618039674379 + (3043962572657975809 : Int) * 9) * (16447278153206013224793 : Int) = (1828490004547109683580 : Int) * 9 * 49341834459618039674379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH5)) = N3.frac (1828490004547109683580) (16447278153206013224793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16447278153206013224793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16447278153206013224793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1828490004547109683580 : Int) * 16447278153206013224793 = (1828490004547109683580 : Int) * 16447278153206013224793 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH5)) = q11EdgeS002G011082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 4 1 q11EdgeS002G011082F01LogH5 q11EdgeS002G011082F01LogH4 q11EdgeS002G011082F01LogH5_exact hBridge32
theorem q11EdgeS002G011082F01LogH3_exact : hsum (q11EdgeS002G011082F01LogY ^ 2) 3 3 = q11EdgeS002G011082F01LogH3 := by
  have hBridge1 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt2 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge6 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge8 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogH3 = N3.frac (73815222435675827487627582925286870941584317) (516433830147953082333391338001127257649795439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F01LogH4 = N3.frac (1828490004547109683580) (16447278153206013224793) := rfl
  have hInt19 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16447278153206013224793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73776261449707583190484476857303893949970777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3043962572657975809 : Int) * (1828490004547109683580 : Int) * (73776261449707583190484476857303893949970777 : Int) = (5565855138320613877586581140425284516220 : Int) * 4485621314510730879489 * 16447278153206013224793 := rfl
  have hBridge23 : ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH4) = N3.frac (5565855138320613877586581140425284516220) (73776261449707583190484476857303893949970777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73776261449707583190484476857303893949970777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (516433830147953082333391338001127257649795439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73776261449707583190484476857303893949970777 + (5565855138320613877586581140425284516220 : Int) * 7) * (516433830147953082333391338001127257649795439 : Int) = (73815222435675827487627582925286870941584317 : Int) * 7 * 73776261449707583190484476857303893949970777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH4)) = N3.frac (73815222435675827487627582925286870941584317) (516433830147953082333391338001127257649795439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (516433830147953082333391338001127257649795439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516433830147953082333391338001127257649795439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73815222435675827487627582925286870941584317 : Int) * 516433830147953082333391338001127257649795439 = (73815222435675827487627582925286870941584317 : Int) * 516433830147953082333391338001127257649795439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH4)) = q11EdgeS002G011082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 3 2 q11EdgeS002G011082F01LogH4 q11EdgeS002G011082F01LogH3 q11EdgeS002G011082F01LogH4_exact hBridge32
theorem q11EdgeS002G011082F01LogH2_exact : hsum (q11EdgeS002G011082F01LogY ^ 2) 2 4 = q11EdgeS002G011082F01LogH2 := by
  have hBridge1 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt2 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge6 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge8 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogH2 = N3.frac (2317650049918005926491474439916837547828997946865252828005009787936) (11582632980230364119279969801870379846548110802456387868607054253355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F01LogH3 = N3.frac (73815222435675827487627582925286870941584317) (516433830147953082333391338001127257649795439) := rfl
  have hInt19 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (516433830147953082333391338001127257649795439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2316526596046072823855993960374075969309622160491277573721410850671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3043962572657975809 : Int) * (73815222435675827487627582925286870941584317 : Int) * (2316526596046072823855993960374075969309622160491277573721410850671 : Int) = (224690774386620527096095908552315703875157274795050856719787453 : Int) * 4485621314510730879489 * 516433830147953082333391338001127257649795439 := rfl
  have hBridge23 : ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH3) = N3.frac (224690774386620527096095908552315703875157274795050856719787453) (2316526596046072823855993960374075969309622160491277573721410850671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2316526596046072823855993960374075969309622160491277573721410850671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11582632980230364119279969801870379846548110802456387868607054253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2316526596046072823855993960374075969309622160491277573721410850671 + (224690774386620527096095908552315703875157274795050856719787453 : Int) * 5) * (11582632980230364119279969801870379846548110802456387868607054253355 : Int) = (2317650049918005926491474439916837547828997946865252828005009787936 : Int) * 5 * 2316526596046072823855993960374075969309622160491277573721410850671 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH3)) = N3.frac (2317650049918005926491474439916837547828997946865252828005009787936) (11582632980230364119279969801870379846548110802456387868607054253355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11582632980230364119279969801870379846548110802456387868607054253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11582632980230364119279969801870379846548110802456387868607054253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2317650049918005926491474439916837547828997946865252828005009787936 : Int) * 11582632980230364119279969801870379846548110802456387868607054253355 = (2317650049918005926491474439916837547828997946865252828005009787936 : Int) * 11582632980230364119279969801870379846548110802456387868607054253355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH3)) = q11EdgeS002G011082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 2 3 q11EdgeS002G011082F01LogH3 q11EdgeS002G011082F01LogH2 q11EdgeS002G011082F01LogH3_exact hBridge32
theorem q11EdgeS002G011082F01LogH1_exact : hsum (q11EdgeS002G011082F01LogY ^ 2) 1 5 = q11EdgeS002G011082F01LogH1 := by
  have hBridge1 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt2 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge6 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge8 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogH1 = N3.frac (17325489964767226050113828552808251799808694605397455192041781262734245308847841234352089) (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F01LogH2 = N3.frac (2317650049918005926491474439916837547828997946865252828005009787936) (11582632980230364119279969801870379846548110802456387868607054253355) := rfl
  have hInt19 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11582632980230364119279969801870379846548110802456387868607054253355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3043962572657975809 : Int) * (2317650049918005926491474439916837547828997946865252828005009787936 : Int) * (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 : Int) = (7054840008469299375687921805351538714402832684777035453512406966466975302662108040224 : Int) * 4485621314510730879489 * 11582632980230364119279969801870379846548110802456387868607054253355 := rfl
  have hBridge23 : ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH2) = N3.frac (7054840008469299375687921805351538714402832684777035453512406966466975302662108040224) (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 + (7054840008469299375687921805351538714402832684777035453512406966466975302662108040224 : Int) * 3) * (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 : Int) = (17325489964767226050113828552808251799808694605397455192041781262734245308847841234352089 : Int) * 3 * 51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH2)) = N3.frac (17325489964767226050113828552808251799808694605397455192041781262734245308847841234352089) (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17325489964767226050113828552808251799808694605397455192041781262734245308847841234352089 : Int) * 51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 = (17325489964767226050113828552808251799808694605397455192041781262734245308847841234352089 : Int) * 51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH2)) = q11EdgeS002G011082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 1 4 q11EdgeS002G011082F01LogH2 q11EdgeS002G011082F01LogH1 q11EdgeS002G011082F01LogH2_exact hBridge32
theorem q11EdgeS002G011082F01LogH0_exact : hsum (q11EdgeS002G011082F01LogY ^ 2) 0 6 = q11EdgeS002G011082F01LogH0 := by
  have hBridge1 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt2 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge6 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge8 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F01LogH0 = N3.frac (233104563331773276763745553351755558129023681041458667306215916504798291301722713384484043597543829579388125956) (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F01LogH1 = N3.frac (17325489964767226050113828552808251799808694605397455192041781262734245308847841234352089) (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595) := rfl
  have hInt19 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3043962572657975809 : Int) * (17325489964767226050113828552808251799808694605397455192041781262734245308847841234352089 : Int) * (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 : Int) = (52738143005712788064698987511382764855490611838862994666842580770498882490948015769459652780089282350615001 : Int) * 4485621314510730879489 * 51955305374276270252214421893008700783282875318138034469764806567303335000635537378935595 := rfl
  have hBridge23 : ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH1) = N3.frac (52738143005712788064698987511382764855490611838862994666842580770498882490948015769459652780089282350615001) (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 + (52738143005712788064698987511382764855490611838862994666842580770498882490948015769459652780089282350615001 : Int) * 1) * (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 : Int) = (233104563331773276763745553351755558129023681041458667306215916504798291301722713384484043597543829579388125956 : Int) * 1 * 233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH1)) = N3.frac (233104563331773276763745553351755558129023681041458667306215916504798291301722713384484043597543829579388125956) (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233104563331773276763745553351755558129023681041458667306215916504798291301722713384484043597543829579388125956 : Int) * 233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 = (233104563331773276763745553351755558129023681041458667306215916504798291301722713384484043597543829579388125956 : Int) * 233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F01LogY ^ 2) * q11EdgeS002G011082F01LogH1)) = q11EdgeS002G011082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 0 5 q11EdgeS002G011082F01LogH1 q11EdgeS002G011082F01LogH0 q11EdgeS002G011082F01LogH1_exact hBridge32
theorem q11EdgeS002G011082F01LogP0_exact : (q11EdgeS002G011082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F01LogP0 := by
  have hBridge1 : q11EdgeS002G011082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082F01LogP1_exact : (q11EdgeS002G011082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F01LogP1 := by
  have hBridge1 : q11EdgeS002G011082F01LogP1 = N3.frac (3043962572657975809) (4485621314510730879489) := rfl
  have hBridge2 : q11EdgeS002G011082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt4 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge8 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge10 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3043962572657975809 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 1 * 4485621314510730879489 := rfl
  have hBridge15 : (q11EdgeS002G011082F01LogP0 * (q11EdgeS002G011082F01LogY ^ 2)) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3043962572657975809 : Int) * 4485621314510730879489 = (3043962572657975809 : Int) * 4485621314510730879489 := rfl
  have hBridge19 : (q11EdgeS002G011082F01LogP0 * (q11EdgeS002G011082F01LogY ^ 2)) = q11EdgeS002G011082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 0 q11EdgeS002G011082F01LogP0 q11EdgeS002G011082F01LogP1 q11EdgeS002G011082F01LogP0_exact hBridge19
theorem q11EdgeS002G011082F01LogP2_exact : (q11EdgeS002G011082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F01LogP2 := by
  have hBridge1 : q11EdgeS002G011082F01LogP2 = N3.frac (9265708143742562656187773661229204481) (20120798577192977233768493688355607440901121) := rfl
  have hBridge2 : q11EdgeS002G011082F01LogP1 = N3.frac (3043962572657975809) (4485621314510730879489) := rfl
  have hBridge3 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt4 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge8 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge10 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge9.trans hBridge8
  have hInt11 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20120798577192977233768493688355607440901121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3043962572657975809 : Int) * (3043962572657975809 : Int) * (20120798577192977233768493688355607440901121 : Int) = (9265708143742562656187773661229204481 : Int) * 4485621314510730879489 * 4485621314510730879489 := rfl
  have hBridge15 : (q11EdgeS002G011082F01LogP1 * (q11EdgeS002G011082F01LogY ^ 2)) = N3.frac (9265708143742562656187773661229204481) (20120798577192977233768493688355607440901121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20120798577192977233768493688355607440901121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20120798577192977233768493688355607440901121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9265708143742562656187773661229204481 : Int) * 20120798577192977233768493688355607440901121 = (9265708143742562656187773661229204481 : Int) * 20120798577192977233768493688355607440901121 := rfl
  have hBridge19 : (q11EdgeS002G011082F01LogP1 * (q11EdgeS002G011082F01LogY ^ 2)) = q11EdgeS002G011082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 1 q11EdgeS002G011082F01LogP1 q11EdgeS002G011082F01LogP2 q11EdgeS002G011082F01LogP1_exact hBridge19
theorem q11EdgeS002G011082F01LogP3_exact : (q11EdgeS002G011082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F01LogP3 := by
  have hBridge1 : q11EdgeS002G011082F01LogP3 = N3.frac (28204468798724568540637388180227445184154862884812400129) (90254282962834006124259504949639323479595668590569256119016007169) := rfl
  have hBridge2 : q11EdgeS002G011082F01LogP2 = N3.frac (9265708143742562656187773661229204481) (20120798577192977233768493688355607440901121) := rfl
  have hBridge3 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt4 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge8 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge10 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge9.trans hBridge8
  have hInt11 : (20120798577192977233768493688355607440901121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (90254282962834006124259504949639323479595668590569256119016007169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9265708143742562656187773661229204481 : Int) * (3043962572657975809 : Int) * (90254282962834006124259504949639323479595668590569256119016007169 : Int) = (28204468798724568540637388180227445184154862884812400129 : Int) * 20120798577192977233768493688355607440901121 * 4485621314510730879489 := rfl
  have hBridge15 : (q11EdgeS002G011082F01LogP2 * (q11EdgeS002G011082F01LogY ^ 2)) = N3.frac (28204468798724568540637388180227445184154862884812400129) (90254282962834006124259504949639323479595668590569256119016007169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (90254282962834006124259504949639323479595668590569256119016007169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (90254282962834006124259504949639323479595668590569256119016007169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28204468798724568540637388180227445184154862884812400129 : Int) * 90254282962834006124259504949639323479595668590569256119016007169 = (28204468798724568540637388180227445184154862884812400129 : Int) * 90254282962834006124259504949639323479595668590569256119016007169 := rfl
  have hBridge19 : (q11EdgeS002G011082F01LogP2 * (q11EdgeS002G011082F01LogY ^ 2)) = q11EdgeS002G011082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 2 q11EdgeS002G011082F01LogP2 q11EdgeS002G011082F01LogP3 q11EdgeS002G011082F01LogP2_exact hBridge19
theorem q11EdgeS002G011082F01LogP4_exact : (q11EdgeS002G011082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F01LogP4 := by
  have hBridge1 : q11EdgeS002G011082F01LogP4 = N3.frac (85853347405017246149804926798149368451281241122208343122082484576110479361) (404846535383970937030242248516950915194412015466010658205959531693272740264692499056641) := rfl
  have hBridge2 : q11EdgeS002G011082F01LogP3 = N3.frac (28204468798724568540637388180227445184154862884812400129) (90254282962834006124259504949639323479595668590569256119016007169) := rfl
  have hBridge3 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt4 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge8 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge10 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge9.trans hBridge8
  have hInt11 : (90254282962834006124259504949639323479595668590569256119016007169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (404846535383970937030242248516950915194412015466010658205959531693272740264692499056641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28204468798724568540637388180227445184154862884812400129 : Int) * (3043962572657975809 : Int) * (404846535383970937030242248516950915194412015466010658205959531693272740264692499056641 : Int) = (85853347405017246149804926798149368451281241122208343122082484576110479361 : Int) * 90254282962834006124259504949639323479595668590569256119016007169 * 4485621314510730879489 := rfl
  have hBridge15 : (q11EdgeS002G011082F01LogP3 * (q11EdgeS002G011082F01LogY ^ 2)) = N3.frac (85853347405017246149804926798149368451281241122208343122082484576110479361) (404846535383970937030242248516950915194412015466010658205959531693272740264692499056641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (404846535383970937030242248516950915194412015466010658205959531693272740264692499056641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (404846535383970937030242248516950915194412015466010658205959531693272740264692499056641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85853347405017246149804926798149368451281241122208343122082484576110479361 : Int) * 404846535383970937030242248516950915194412015466010658205959531693272740264692499056641 = (85853347405017246149804926798149368451281241122208343122082484576110479361 : Int) * 404846535383970937030242248516950915194412015466010658205959531693272740264692499056641 := rfl
  have hBridge19 : (q11EdgeS002G011082F01LogP3 * (q11EdgeS002G011082F01LogY ^ 2)) = q11EdgeS002G011082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 3 q11EdgeS002G011082F01LogP3 q11EdgeS002G011082F01LogP4 q11EdgeS002G011082F01LogP3_exact hBridge19
theorem q11EdgeS002G011082F01LogP5_exact : (q11EdgeS002G011082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F01LogP5 := by
  have hBridge1 : q11EdgeS002G011082F01LogP5 = N3.frac (261334376238275248008691575469136508333335813831280326163661812178749393065558791222931778049) (1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449) := rfl
  have hBridge2 : q11EdgeS002G011082F01LogP4 = N3.frac (85853347405017246149804926798149368451281241122208343122082484576110479361) (404846535383970937030242248516950915194412015466010658205959531693272740264692499056641) := rfl
  have hBridge3 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt4 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge8 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge10 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge9.trans hBridge8
  have hInt11 : (404846535383970937030242248516950915194412015466010658205959531693272740264692499056641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85853347405017246149804926798149368451281241122208343122082484576110479361 : Int) * (3043962572657975809 : Int) * (1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449 : Int) = (261334376238275248008691575469136508333335813831280326163661812178749393065558791222931778049 : Int) * 404846535383970937030242248516950915194412015466010658205959531693272740264692499056641 * 4485621314510730879489 := rfl
  have hBridge15 : (q11EdgeS002G011082F01LogP4 * (q11EdgeS002G011082F01LogY ^ 2)) = N3.frac (261334376238275248008691575469136508333335813831280326163661812178749393065558791222931778049) (1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (261334376238275248008691575469136508333335813831280326163661812178749393065558791222931778049 : Int) * 1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449 = (261334376238275248008691575469136508333335813831280326163661812178749393065558791222931778049 : Int) * 1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449 := rfl
  have hBridge19 : (q11EdgeS002G011082F01LogP4 * (q11EdgeS002G011082F01LogY ^ 2)) = q11EdgeS002G011082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 4 q11EdgeS002G011082F01LogP4 q11EdgeS002G011082F01LogP5 q11EdgeS002G011082F01LogP4_exact hBridge19
theorem q11EdgeS002G011082F01LogP6_exact : (q11EdgeS002G011082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F01LogP6 := by
  have hBridge1 : q11EdgeS002G011082F01LogP6 = N3.frac (795492060218227706397364219492959350926229965811639109456448964851126173529995987258736476182537818041599216641) (8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561) := rfl
  have hBridge2 : q11EdgeS002G011082F01LogP5 = N3.frac (261334376238275248008691575469136508333335813831280326163661812178749393065558791222931778049) (1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449) := rfl
  have hBridge3 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hInt4 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge8 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge10 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge9.trans hBridge8
  have hInt11 : (1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (261334376238275248008691575469136508333335813831280326163661812178749393065558791222931778049 : Int) * (3043962572657975809 : Int) * (8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561 : Int) = (795492060218227706397364219492959350926229965811639109456448964851126173529995987258736476182537818041599216641 : Int) * 1815988248224162836174136527513590976863648237113920553077005770836580200669338431444529225543613560756136449 * 4485621314510730879489 := rfl
  have hBridge15 : (q11EdgeS002G011082F01LogP5 * (q11EdgeS002G011082F01LogY ^ 2)) = N3.frac (795492060218227706397364219492959350926229965811639109456448964851126173529995987258736476182537818041599216641) (8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (795492060218227706397364219492959350926229965811639109456448964851126173529995987258736476182537818041599216641 : Int) * 8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561 = (795492060218227706397364219492959350926229965811639109456448964851126173529995987258736476182537818041599216641 : Int) * 8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561 := rfl
  have hBridge19 : (q11EdgeS002G011082F01LogP5 * (q11EdgeS002G011082F01LogY ^ 2)) = q11EdgeS002G011082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01LogY ^ 2) 5 q11EdgeS002G011082F01LogP5 q11EdgeS002G011082F01LogP6 q11EdgeS002G011082F01LogP5_exact hBridge19
def q11EdgeS002G011082F01LogPositive : QI := ⟨((2991195937999 : Rat) / 1099511627776), ((2991195938001 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082F01LogPositive_exact : logPos q11EdgeS002G011082F01LogArgument q11EdgeS002G011082F01LogK = q11EdgeS002G011082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082F01LogArgument q11EdgeS002G011082F01LogK q11EdgeS002G011082F01LogDown q11EdgeS002G011082F01LogUp q11EdgeS002G011082F01LogY q11EdgeS002G011082F01LogH0 q11EdgeS002G011082F01LogP6 q11EdgeS002G011082F01LogPositive
    q11EdgeS002G011082F01LogDown_exact q11EdgeS002G011082F01LogUp_exact q11EdgeS002G011082F01LogY_exact q11EdgeS002G011082F01LogH0_exact q11EdgeS002G011082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F01LogDown = N3.frac (32615042815) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G011082F01LogUp = N3.frac (1043681370081) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082F01LogY = N3.frac (-1744695553) (66974781183) := rfl
  have hBridge7 : q11EdgeS002G011082F01LogH0 = N3.frac (233104563331773276763745553351755558129023681041458667306215916504798291301722713384484043597543829579388125956) (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955) := rfl
  have hBridge8 : q11EdgeS002G011082F01LogP6 = N3.frac (795492060218227706397364219492959350926229965811639109456448964851126173529995987258736476182537818041599216641) (8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (32615042815 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32615042814 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (66974781183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66974781182 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-1744695553 : Int) * 1 < (0 : Int) * 66974781183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1744695552 rfl
  have hBridge16 : q11EdgeS002G011082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082F01LogY) = N3.frac (1744695553) (66974781183) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-1744695553) (66974781183))
  have hInt18 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-1744695553 : Int) * (233104563331773276763745553351755558129023681041458667306215916504798291301722713384484043597543829579388125956 : Int) * (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 : Int) = (-406696495028951699573945098556332167010740616544723345482461398783740881996114199281002890064092841189748323816437073668 : Int) * 66974781183 * 233051825188767563975680854364244175364168190429619804311549073924027792419231765368714583944763740297037510955 := rfl
  have hBridge22 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0) = N3.frac (-406696495028951699573945098556332167010740616544723345482461398783740881996114199281002890064092841189748323816437073668) (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-406696495028951699573945098556332167010740616544723345482461398783740881996114199281002890064092841189748323816437073668 : Int) * (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 : Int) = (-813392990057903399147890197112664334021481233089446690964922797567481763992228398562005780128185682379496647632874147336 : Int) * 1 * 15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) = N3.frac (-813392990057903399147890197112664334021481233089446690964922797567481763992228398562005780128185682379496647632874147336) (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545565556402930319967317152223830135018470998051737046913937692984871641010959840964459685044126419539849770350264774219041939833732635345663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1744695553 : Int) * (795492060218227706397364219492959350926229965811639109456448964851126173529995987258736476182537818041599216641 : Int) * (545565556402930319967317152223830135018470998051737046913937692984871641010959840964459685044126419539849770350264774219041939833732635345663 : Int) = (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473 : Int) * 66974781183 * 8145835593135308742906612151100876483149838170210913593959202424123456221474876527547843426361798368786613409938802490451459394561 := rfl
  have hBridge32 : ((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) = N3.frac (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473) (545565556402930319967317152223830135018470998051737046913937692984871641010959840964459685044126419539849770350264774219041939833732635345663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (66974781183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-1744695553 : Int) * (-1744695553 : Int) * (4485621314510730879489 : Int) = (3043962572657975809 : Int) * 66974781183 * 66974781183 := rfl
  have hBridge37 : (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) = N3.frac (3043962572657975809) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082F01LogY ^ 2) = (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogY) := pow_two q11EdgeS002G011082F01LogY
  have hBridge39 : (q11EdgeS002G011082F01LogY ^ 2) = N3.frac (3043962572657975809) (4485621314510730879489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4485621314510730879489 - (3043962572657975809 : Int) * 1) * (4485621314510730879489 : Int) = (4482577351938072903680 : Int) * 1 * 4485621314510730879489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2)) = N3.frac (4482577351938072903680) (4485621314510730879489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (545565556402930319967317152223830135018470998051737046913937692984871641010959840964459685044126419539849770350264774219041939833732635345663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4485621314510730879489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (545195333190094757059533425609308942970149185985495322766426618569382454770262221110148947633179379500606424212240792973924904002998826434560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4482577351938072903680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473 : Int) * 4485621314510730879489 * (545195333190094757059533425609308942970149185985495322766426618569382454770262221110148947633179379500606424212240792973924904002998826434560 : Int) = (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473 : Int) * 545565556402930319967317152223830135018470998051737046913937692984871641010959840964459685044126419539849770350264774219041939833732635345663 * (4482577351938072903680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))) = N3.frac (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473) (545195333190094757059533425609308942970149185985495322766426618569382454770262221110148947633179379500606424212240792973924904002998826434560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (545195333190094757059533425609308942970149185985495322766426618569382454770262221110148947633179379500606424212240792973924904002998826434560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473 : Int) * (272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280 : Int) = (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473 : Int) * 1 * 545195333190094757059533425609308942970149185985495322766426618569382454770262221110148947633179379500606424212240792973924904002998826434560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2)))) = N3.frac (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473) (272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G011082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G011082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G011082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G011082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1043681370081 : Int) * 34359738368 - (32615042815 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS002G011082F01LogUp - q11EdgeS002G011082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1043681370080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (32615042815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (1043681370080 : Int) = (1 : Int) * 1099511627776 * (32615042815 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082F01LogUp - q11EdgeS002G011082F01LogDown) / q11EdgeS002G011082F01LogDown) = N3.frac (1) (1043681370080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4198004065563729629358407377191678860870148732088313985301484962984244901731019102548146896775481222154669466434254105899221760823090963546112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-813392990057903399147890197112664334021481233089446690964922797567481763992228398562005780128185682379496647632874147336 : Int) * 272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280 - (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473 : Int) * 15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765) * (4198004065563729629358407377191678860870148732088313985301484962984244901731019102548146896775481222154669466434254105899221760823090963546112 : Int) = (-218765819727524872796342735081632559403038719882029092604915907070921459311701829155068256902385717705399832440445450739244318580229418376873 : Int) * 15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 * 272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) = N3.frac (-218765819727524872796342735081632559403038719882029092604915907070921459311701829155068256902385717705399832440445450739244318580229418376873) (4198004065563729629358407377191678860870148732088313985301484962984244901731019102548146896775481222154669466434254105899221760823090963546112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4198004065563729629358407377191678860870148732088313985301484962984244901731019102548146896775481222154669466434254105899221760823090963546112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-218765819727524872796342735081632559403038719882029092604915907070921459311701829155068256902385717705399832440445450739244318580229418376873 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 4198004065563729629358407377191678860870148732088313985301484962984244901731019102548146896775481222154669466434254105899221760823090963546112) * (2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 : Int) = (5445753530679332294653026849488877349927761665582116322256198856747993013122736654976829570356634597984367177771313163827031248244180754766153947725914671683 : Int) * 4198004065563729629358407377191678860870148732088313985301484962984244901731019102548146896775481222154669466434254105899221760823090963546112 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) + ((q11EdgeS002G011082F01LogK : Rat) * L2.lo)) = N3.frac (5445753530679332294653026849488877349927761665582116322256198856747993013122736654976829570356634597984367177771313163827031248244180754766153947725914671683) (2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-813392990057903399147890197112664334021481233089446690964922797567481763992228398562005780128185682379496647632874147336 : Int) * 272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280 + (1387891459909550088892871004670682094370759852406908789909546756147213141999690311078162190394564147391501322281836297473 : Int) * 15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765) * (20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560 : Int) = (-1093829098637624363767978390582092083325691464690860420491482518083943342912438945328670460643976280620962184881464374997930389269744302073523 : Int) * 15608594996316475266719178754487744224197443892832861155649279185828052563288593686532456573681436465026726719354090359765 * 272597666595047378529766712804654471485074592992747661383213309284691227385131110555074473816589689750303212106120396486962452001499413217280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) = N3.frac (-1093829098637624363767978390582092083325691464690860420491482518083943342912438945328670460643976280620962184881464374997930389269744302073523) (20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1043681370080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1093829098637624363767978390582092083325691464690860420491482518083943342912438945328670460643976280620962184881464374997930389269744302073523 : Int) * 1043681370080 + (1 : Int) * 20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560) * (20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560 : Int) = (-1093829098617512842254271840061126558335740602288138146481528897846656616987707447597062416615929587633011589699586883290263832768038437299891 : Int) * 20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560 * 1043681370080 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) + ((q11EdgeS002G011082F01LogUp - q11EdgeS002G011082F01LogDown) / q11EdgeS002G011082F01LogDown)) = N3.frac (-1093829098617512842254271840061126558335740602288138146481528897846656616987707447597062416615929587633011589699586883290263832768038437299891) (20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1093829098617512842254271840061126558335740602288138146481528897846656616987707447597062416615929587633011589699586883290263832768038437299891 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560) * (2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 : Int) = (5445753530681250278834564660449485911564364176479356092550431569698672502189512110207348270568218630323935364573047133977888329606122448711319432651800999357 : Int) * 20990020327818648146792036885958394304350743660441569926507424814921224508655095512740734483877406110773347332171270529496108804115454817730560 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) + ((q11EdgeS002G011082F01LogUp - q11EdgeS002G011082F01LogDown) / q11EdgeS002G011082F01LogDown)) + ((q11EdgeS002G011082F01LogK : Rat) * L2.hi)) = N3.frac (5445753530681250278834564660449485911564364176479356092550431569698672502189512110207348270568218630323935364573047133977888329606122448711319432651800999357) (2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991195937999 : Int) * 2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 ≤ (5445753530679332294653026849488877349927761665582116322256198856747993013122736654976829570356634597984367177771313163827031248244180754766153947725914671683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102158832969589792838853912686785951864357262271330600515666577443507494097495407582340737439351228542213362755983813701374612740687151128854160655943467008 rfl
  have hInt115 : (5445753530679332294653026849488877349927761665582116322256198856747993013122736654976829570356634597984367177771313163827031248244180754766153947725914671683 : Int) * 1099511627776 < ((2991195937999 : Int)+1) * 2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1899605495778984287322435005422954715893701634789213406452586063749999176726087767384541442190680939919905485298069543374899191362730704871145839344056532991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) + ((q11EdgeS002G011082F01LogK : Rat) * L2.lo))) = N3.frac (2991195937999) 1099511627776 := root129_rdn_cert (2991195937999 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991195938001 : Int)-1) * 2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 < (5445753530681250278834564660449485911564364176479356092550431569698672502189512110207348270568218630323935364573047133977888329606122448711319432651800999357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 209240413712273328868058815199898623019176466786927274897574965316276763264941615061973566897761703399451414585796266430083734288974911682521021038599340031 rfl
  have hInt119 : (5445753530681250278834564660449485911564364176479356092550431569698672502189512110207348270568218630323935364573047133977888329606122448711319432651800999357 : Int) * 1099511627776 ≤ (2991195938001 : Int) * 2001764328748574080161288918109740667758058897060544006968252641193506670823583174966882179630032168462118848054053357076273804103417856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1792523915036300751293230102909842044738882430273616732070677675877229907558641559904908612732270465062667433468257090646190069814442944317478978961400659968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) + ((q11EdgeS002G011082F01LogUp - q11EdgeS002G011082F01LogDown) / q11EdgeS002G011082F01LogDown)) + ((q11EdgeS002G011082F01LogK : Rat) * L2.hi))) = N3.frac (2991195938001) 1099511627776 := root129_rup_cert (2991195938001 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082F01LogPositive.lo = N3.frac (2991195937999) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G011082F01LogPositive.hi = N3.frac (2991195938001) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991195937999 : Int) * 1099511627776 = (2991195937999 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) + ((q11EdgeS002G011082F01LogK : Rat) * L2.lo))) = q11EdgeS002G011082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991195938001 : Int) * 1099511627776 = (2991195938001 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082F01LogY * q11EdgeS002G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082F01LogY) * q11EdgeS002G011082F01LogP6) / ((1 : Rat) - (q11EdgeS002G011082F01LogY ^ 2))))) + ((q11EdgeS002G011082F01LogUp - q11EdgeS002G011082F01LogDown) / q11EdgeS002G011082F01LogDown)) + ((q11EdgeS002G011082F01LogK : Rat) * L2.hi))) = q11EdgeS002G011082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082F01LogValue : QI := ⟨((2991195937999 : Rat) / 1099511627776), ((2991195938001 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082F01LogValue_exact : logI q11EdgeS002G011082F01LogArgument = q11EdgeS002G011082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082F01LogArgument q11EdgeS002G011082F01LogK q11EdgeS002G011082F01LogPositive q11EdgeS002G011082F01LogValue q11EdgeS002G011082F01LogK_exact q11EdgeS002G011082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F01LogArgument = N3.frac (93615900809420942827776185040272516493721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (93615900809420942827776185040272516493721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93615900809420942827776185040272516493720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F01LogPositive.lo = N3.frac (2991195937999) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G011082F01LogPositive.hi = N3.frac (2991195938001) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G011082F01LogValue.lo = N3.frac (2991195937999) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G011082F01LogValue.hi = N3.frac (2991195938001) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2991195937999 : Int) * 1099511627776 = (2991195937999 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G011082F01LogPositive.lo = q11EdgeS002G011082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2991195938001 : Int) * 1099511627776 = (2991195938001 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G011082F01LogPositive.hi = q11EdgeS002G011082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082F01AtanMagnitude : Rat := ((305708585652463045061 : Rat) / 12576226293750000000)
def q11EdgeS002G011082F01AtanReduced : Rat := ((12576226293750000000 : Rat) / 305708585652463045061)
def q11EdgeS002G011082F01AtanRatio : Rat := ((12576226293750000000 : Rat) / 305708585652463045061)
def q11EdgeS002G011082F01AtanDown : Rat := ((45231660779 : Rat) / 1099511627776)
def q11EdgeS002G011082F01AtanUp : Rat := ((11307915195 : Rat) / 274877906944)
def q11EdgeS002G011082F01AtanIndex : Nat := 0
theorem q11EdgeS002G011082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082F01AtanArgument = q11EdgeS002G011082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082F01AtanArgument = N3.frac (305708585652463045061) (12576226293750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (0 : Int) * 12576226293750000000 ≤ (305708585652463045061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305708585652463045061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082F01AtanMagnitude = N3.frac (305708585652463045061) (12576226293750000000) := rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305708585652463045061 : Int) * 12576226293750000000 = (305708585652463045061 : Int) * 12576226293750000000 := rfl
  have hBridge11 : q11EdgeS002G011082F01AtanArgument = q11EdgeS002G011082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082F01AtanMagnitude = q11EdgeS002G011082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G011082F01AtanMagnitude = N3.frac (305708585652463045061) (12576226293750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (1 : Int) * 12576226293750000000 < (305708585652463045061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293132359358713045060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12576226293750000000 * (305708585652463045061 : Int) = (12576226293750000000 : Int) * 1 * (305708585652463045061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082F01AtanMagnitude) = N3.frac (12576226293750000000) (305708585652463045061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082F01AtanReduced = N3.frac (12576226293750000000) (305708585652463045061) := rfl
  have hInt14 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12576226293750000000 : Int) * 305708585652463045061 = (12576226293750000000 : Int) * 305708585652463045061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082F01AtanMagnitude) = q11EdgeS002G011082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082F01AtanIndex_exact : atIdx q11EdgeS002G011082F01AtanReduced = q11EdgeS002G011082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G011082F01AtanReduced = N3.frac (12576226293750000000) (305708585652463045061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (305708585652463045061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305708585652463045060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12576226293750000000 : Int) * 8 < (1 : Int) * 305708585652463045061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205098775302463045060 rfl
  have hBridge13 : q11EdgeS002G011082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082F01AtanIndex]
theorem q11EdgeS002G011082F01AtanRatio_exact : (q11EdgeS002G011082F01AtanReduced - (q11EdgeS002G011082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082F01AtanReduced * ((q11EdgeS002G011082F01AtanIndex : Rat) / 4)) = q11EdgeS002G011082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G011082F01AtanReduced = N3.frac (12576226293750000000) (305708585652463045061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12576226293750000000 : Int) * 1 - (0 : Int) * 305708585652463045061) * (305708585652463045061 : Int) = (12576226293750000000 : Int) * 305708585652463045061 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082F01AtanReduced - ((q11EdgeS002G011082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12576226293750000000) (305708585652463045061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12576226293750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 305708585652463045061 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082F01AtanReduced * ((q11EdgeS002G011082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082F01AtanReduced * ((q11EdgeS002G011082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12576226293750000000 : Int) * 1 * (305708585652463045061 : Int) = (12576226293750000000 : Int) * 305708585652463045061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F01AtanReduced - ((q11EdgeS002G011082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F01AtanReduced * ((q11EdgeS002G011082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12576226293750000000) (305708585652463045061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082F01AtanRatio = N3.frac (12576226293750000000) (305708585652463045061) := rfl
  have hInt35 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (305708585652463045061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12576226293750000000 : Int) * 305708585652463045061 = (12576226293750000000 : Int) * 305708585652463045061 := rfl
  have hBridge38 : ((q11EdgeS002G011082F01AtanReduced - ((q11EdgeS002G011082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F01AtanReduced * ((q11EdgeS002G011082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082F01AtanDown_exact : rdn q11EdgeS002G011082F01AtanRatio = q11EdgeS002G011082F01AtanDown := by
  have hBridge1 : q11EdgeS002G011082F01AtanRatio = N3.frac (12576226293750000000) (305708585652463045061) := rfl
  have hInt2 : 0 < (305708585652463045061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (45231660779 : Int) * 305708585652463045061 ≤ (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60319195167456637481 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 < ((45231660779 : Int)+1) * 305708585652463045061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 245389390485006407579 rfl
  have hBridge5 : (rdn q11EdgeS002G011082F01AtanRatio) = N3.frac (45231660779) 1099511627776 := root129_rdn_cert (45231660779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45231660779 : Int) * 1099511627776 = (45231660779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082F01AtanRatio) = q11EdgeS002G011082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082F01AtanUp_exact : rup q11EdgeS002G011082F01AtanRatio = q11EdgeS002G011082F01AtanUp := by
  have hBridge1 : q11EdgeS002G011082F01AtanRatio = N3.frac (12576226293750000000) (305708585652463045061) := rfl
  have hInt2 : 0 < (305708585652463045061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((45231660780 : Int)-1) * 305708585652463045061 < (12576226293750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60319195167456637480 rfl
  have hInt4 : (12576226293750000000 : Int) * 1099511627776 ≤ (45231660780 : Int) * 305708585652463045061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245389390485006407580 rfl
  have hBridge5 : (rup q11EdgeS002G011082F01AtanRatio) = N3.frac (45231660780) 1099511627776 := root129_rup_cert (45231660780 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F01AtanUp = N3.frac (11307915195) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45231660780 : Int) * 274877906944 = (11307915195 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082F01AtanRatio) = q11EdgeS002G011082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082F01AtanH0 : Rat := ((8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G011082F01AtanH1 : Rat := ((2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G011082F01AtanH2 : Rat := ((1222946866442121707388966502485903263697251851713367283112697204026520265293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G011082F01AtanH3 : Rat := ((144498478221353449792148810725334945273912577278095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G011082F01AtanH4 : Rat := ((13279770887529482179786367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F01AtanP1 : Rat := ((2045903136826526886841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082F01AtanP2 : Rat := ((4185719645276622396235784761423075218959281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082F01AtanP3 : Rat := ((8563576952147859175546328178252742149092241927832204944873721321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082F01AtanP4 : Rat := ((17520248948854653621418716605859635707966951200783308373268218119531125561316736036961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082F01AtanP5 : Rat := ((35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082F01AtanP6 : Rat := ((73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082F01AtanH6_exact : hsum (-q11EdgeS002G011082F01AtanDown ^ 2) 6 0 = q11EdgeS002G011082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge8 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (-2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082F01AtanH5_exact : hsum (-q11EdgeS002G011082F01AtanDown ^ 2) 5 1 = q11EdgeS002G011082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge8 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (-2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2045903136826526886841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH6)) = q11EdgeS002G011082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F01AtanDown ^ 2) 5 0 q11EdgeS002G011082F01AtanH6 q11EdgeS002G011082F01AtanH5 q11EdgeS002G011082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fa2e59506e4cacc4 : q11EdgeS002G011082F01AtanH4 = N3.frac (13279770887529482179786367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanH4_exact : hsum (-q11EdgeS002G011082F01AtanDown ^ 2) 4 2 = q11EdgeS002G011082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge8 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (-2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F01AtanH4 = N3.frac (13279770887529482179786367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa2e59506e4cacc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2045903136826526886841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2045903136826526886841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH5) = N3.frac (-2045903136826526886841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2045903136826526886841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279770887529482179786367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH5)) = N3.frac (13279770887529482179786367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279770887529482179786367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279770887529482179786367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH5)) = q11EdgeS002G011082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F01AtanDown ^ 2) 4 1 q11EdgeS002G011082F01AtanH5 q11EdgeS002G011082F01AtanH4 q11EdgeS002G011082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_14ce52284372cd95 : q11EdgeS002G011082F01AtanH3 = N3.frac (144498478221353449792148810725334945273912577278095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanH3_exact : hsum (-q11EdgeS002G011082F01AtanDown ^ 2) 3 3 = q11EdgeS002G011082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge8 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (-2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F01AtanH3 = N3.frac (144498478221353449792148810725334945273912577278095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14ce52284372cd95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F01AtanH4 = N3.frac (13279770887529482179786367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fa2e59506e4cacc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2045903136826526886841 : Int) * (13279770887529482179786367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-27169124915134158573712530511010524574963496647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH4) = N3.frac (-27169124915134158573712530511010524574963496647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-27169124915134158573712530511010524574963496647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144498478221353449792148810725334945273912577278095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH4)) = N3.frac (144498478221353449792148810725334945273912577278095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144498478221353449792148810725334945273912577278095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144498478221353449792148810725334945273912577278095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH4)) = q11EdgeS002G011082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F01AtanDown ^ 2) 3 2 q11EdgeS002G011082F01AtanH4 q11EdgeS002G011082F01AtanH3 q11EdgeS002G011082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ce2dc1f50057dc7e : q11EdgeS002G011082F01AtanH2 = N3.frac (1222946866442121707388966502485903263697251851713367283112697204026520265293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanH2_exact : hsum (-q11EdgeS002G011082F01AtanDown ^ 2) 2 4 = q11EdgeS002G011082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge8 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (-2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F01AtanH2 = N3.frac (1222946866442121707388966502485903263697251851713367283112697204026520265293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce2dc1f50057dc7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F01AtanH3 = N3.frac (144498478221353449792148810725334945273912577278095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_14ce52284372cd95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2045903136826526886841 : Int) * (144498478221353449792148810725334945273912577278095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-295629889859726602451733105787853554238897764287330973115178693853047895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH3) = N3.frac (-295629889859726602451733105787853554238897764287330973115178693853047895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-295629889859726602451733105787853554238897764287330973115178693853047895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222946866442121707388966502485903263697251851713367283112697204026520265293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH3)) = N3.frac (1222946866442121707388966502485903263697251851713367283112697204026520265293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222946866442121707388966502485903263697251851713367283112697204026520265293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222946866442121707388966502485903263697251851713367283112697204026520265293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH3)) = q11EdgeS002G011082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F01AtanDown ^ 2) 2 3 q11EdgeS002G011082F01AtanH3 q11EdgeS002G011082F01AtanH2 q11EdgeS002G011082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_289a3d7c89f1e4ef : q11EdgeS002G011082F01AtanH1 = N3.frac (2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanH1_exact : hsum (-q11EdgeS002G011082F01AtanDown ^ 2) 1 5 = q11EdgeS002G011082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge8 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (-2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F01AtanH1 = N3.frac (2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_289a3d7c89f1e4ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F01AtanH2 = N3.frac (1222946866442121707388966502485903263697251851713367283112697204026520265293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ce2dc1f50057dc7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2045903136826526886841 : Int) * (1222946866442121707388966502485903263697251851713367283112697204026520265293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2502030830226108429933124007953891312962948230033756162163839083512649530133225463722820710709413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH2) = N3.frac (-2502030830226108429933124007953891312962948230033756162163839083512649530133225463722820710709413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2502030830226108429933124007953891312962948230033756162163839083512649530133225463722820710709413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH2)) = N3.frac (2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH2)) = q11EdgeS002G011082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F01AtanDown ^ 2) 1 4 q11EdgeS002G011082F01AtanH2 q11EdgeS002G011082F01AtanH1 q11EdgeS002G011082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d5d36b4abae3ecac : q11EdgeS002G011082F01AtanH0 = N3.frac (8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanH0_exact : hsum (-q11EdgeS002G011082F01AtanDown ^ 2) 0 6 = q11EdgeS002G011082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge8 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (-2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F01AtanH0 = N3.frac (8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5d36b4abae3ecac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F01AtanH1 = N3.frac (2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_289a3d7c89f1e4ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2045903136826526886841 : Int) * (2464562995658425036736316946617878801053160775091900193126669217951151133746506609812798389701035867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5042257163724153747704833090802301937634927881938227860896621040541000174026682361048520323492900737581754003864391326147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH1) = N3.frac (-5042257163724153747704833090802301937634927881938227860896621040541000174026682361048520323492900737581754003864391326147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5042257163724153747704833090802301937634927881938227860896621040541000174026682361048520323492900737581754003864391326147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH1)) = N3.frac (8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F01AtanDown ^ 2)) * q11EdgeS002G011082F01AtanH1)) = q11EdgeS002G011082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F01AtanDown ^ 2) 0 5 q11EdgeS002G011082F01AtanH1 q11EdgeS002G011082F01AtanH0 q11EdgeS002G011082F01AtanH1_exact hBridge33
theorem q11EdgeS002G011082F01AtanP0_exact : (q11EdgeS002G011082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G011082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f56c9d033abea36f : q11EdgeS002G011082F01AtanP1 = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanP1_exact : (q11EdgeS002G011082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G011082F01AtanP1 = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f56c9d033abea36f
  have hBridge2 : q11EdgeS002G011082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge10 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2045903136826526886841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F01AtanP0 * (q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2045903136826526886841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2045903136826526886841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F01AtanP0 * (q11EdgeS002G011082F01AtanDown ^ 2)) = q11EdgeS002G011082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01AtanDown ^ 2) 0 q11EdgeS002G011082F01AtanP0 q11EdgeS002G011082F01AtanP1 q11EdgeS002G011082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8d24f5a48c67230f : q11EdgeS002G011082F01AtanP2 = N3.frac (4185719645276622396235784761423075218959281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanP2_exact : (q11EdgeS002G011082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G011082F01AtanP2 = N3.frac (4185719645276622396235784761423075218959281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d24f5a48c67230f
  have hBridge2 : q11EdgeS002G011082F01AtanP1 = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f56c9d033abea36f
  have hBridge3 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge10 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2045903136826526886841 : Int) * (2045903136826526886841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4185719645276622396235784761423075218959281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F01AtanP1 * (q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (4185719645276622396235784761423075218959281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4185719645276622396235784761423075218959281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4185719645276622396235784761423075218959281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F01AtanP1 * (q11EdgeS002G011082F01AtanDown ^ 2)) = q11EdgeS002G011082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01AtanDown ^ 2) 1 q11EdgeS002G011082F01AtanP1 q11EdgeS002G011082F01AtanP2 q11EdgeS002G011082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_86b67394c2f5f154 : q11EdgeS002G011082F01AtanP3 = N3.frac (8563576952147859175546328178252742149092241927832204944873721321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanP3_exact : (q11EdgeS002G011082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G011082F01AtanP3 = N3.frac (8563576952147859175546328178252742149092241927832204944873721321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86b67394c2f5f154
  have hBridge2 : q11EdgeS002G011082F01AtanP2 = N3.frac (4185719645276622396235784761423075218959281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8d24f5a48c67230f
  have hBridge3 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge10 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4185719645276622396235784761423075218959281 : Int) * (2045903136826526886841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8563576952147859175546328178252742149092241927832204944873721321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F01AtanP2 * (q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (8563576952147859175546328178252742149092241927832204944873721321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8563576952147859175546328178252742149092241927832204944873721321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8563576952147859175546328178252742149092241927832204944873721321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F01AtanP2 * (q11EdgeS002G011082F01AtanDown ^ 2)) = q11EdgeS002G011082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01AtanDown ^ 2) 2 q11EdgeS002G011082F01AtanP2 q11EdgeS002G011082F01AtanP3 q11EdgeS002G011082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_535fe4b90e0e18bc : q11EdgeS002G011082F01AtanP4 = N3.frac (17520248948854653621418716605859635707966951200783308373268218119531125561316736036961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanP4_exact : (q11EdgeS002G011082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G011082F01AtanP4 = N3.frac (17520248948854653621418716605859635707966951200783308373268218119531125561316736036961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_535fe4b90e0e18bc
  have hBridge2 : q11EdgeS002G011082F01AtanP3 = N3.frac (8563576952147859175546328178252742149092241927832204944873721321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86b67394c2f5f154
  have hBridge3 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge10 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8563576952147859175546328178252742149092241927832204944873721321 : Int) * (2045903136826526886841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17520248948854653621418716605859635707966951200783308373268218119531125561316736036961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F01AtanP3 * (q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (17520248948854653621418716605859635707966951200783308373268218119531125561316736036961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17520248948854653621418716605859635707966951200783308373268218119531125561316736036961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17520248948854653621418716605859635707966951200783308373268218119531125561316736036961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F01AtanP3 * (q11EdgeS002G011082F01AtanDown ^ 2)) = q11EdgeS002G011082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01AtanDown ^ 2) 3 q11EdgeS002G011082F01AtanP3 q11EdgeS002G011082F01AtanP4 q11EdgeS002G011082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1847be86ab34bdf3 : q11EdgeS002G011082F01AtanP5 = N3.frac (35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanP5_exact : (q11EdgeS002G011082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G011082F01AtanP5 = N3.frac (35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1847be86ab34bdf3
  have hBridge2 : q11EdgeS002G011082F01AtanP4 = N3.frac (17520248948854653621418716605859635707966951200783308373268218119531125561316736036961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_535fe4b90e0e18bc
  have hBridge3 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge10 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17520248948854653621418716605859635707966951200783308373268218119531125561316736036961 : Int) * (2045903136826526886841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F01AtanP4 * (q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F01AtanP4 * (q11EdgeS002G011082F01AtanDown ^ 2)) = q11EdgeS002G011082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01AtanDown ^ 2) 4 q11EdgeS002G011082F01AtanP4 q11EdgeS002G011082F01AtanP5 q11EdgeS002G011082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2eceef657903596b : q11EdgeS002G011082F01AtanP6 = N3.frac (73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanP6_exact : (q11EdgeS002G011082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G011082F01AtanP6 = N3.frac (73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2eceef657903596b
  have hBridge2 : q11EdgeS002G011082F01AtanP5 = N3.frac (35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1847be86ab34bdf3
  have hBridge3 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (45231660779 : Int) * (45231660779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2045903136826526886841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F01AtanDown ^ 2) = (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanDown) := pow_two q11EdgeS002G011082F01AtanDown
  have hBridge10 : (q11EdgeS002G011082F01AtanDown ^ 2) = N3.frac (2045903136826526886841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35844732282443396272630448563330103104717960366369819454622100610274620942531078976098522303076731240530201 : Int) * (2045903136826526886841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F01AtanP5 * (q11EdgeS002G011082F01AtanDown ^ 2)) = N3.frac (73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F01AtanP5 * (q11EdgeS002G011082F01AtanDown ^ 2)) = q11EdgeS002G011082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F01AtanDown ^ 2) 5 q11EdgeS002G011082F01AtanP5 q11EdgeS002G011082F01AtanP6 q11EdgeS002G011082F01AtanP5_exact hBridge19
def q11EdgeS002G011082F01AtanSeries : QI := ⟨((6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Rat) / (45045 * 2 ^ 520)), ((6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082F01AtanShifted : QI := ⟨((6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Rat) / (45045 * 2 ^ 520)), ((6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082F01AtanPositive : QI := ⟨((4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G011082F01AtanValue : QI := ⟨((840951327587 : Rat) / 549755813888), ((210237831897 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_daf6e51e5c515ff6 : q11EdgeS002G011082F01AtanSeries.lo = N3.frac (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b0efc154296c7ed : q11EdgeS002G011082F01AtanSeries.hi = N3.frac (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanSeries_exact : atser q11EdgeS002G011082F01AtanRatio = q11EdgeS002G011082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082F01AtanRatio q11EdgeS002G011082F01AtanDown q11EdgeS002G011082F01AtanUp q11EdgeS002G011082F01AtanH0 q11EdgeS002G011082F01AtanP6 q11EdgeS002G011082F01AtanSeries
    q11EdgeS002G011082F01AtanDown_exact q11EdgeS002G011082F01AtanUp_exact q11EdgeS002G011082F01AtanH0_exact q11EdgeS002G011082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F01AtanDown = N3.frac (45231660779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082F01AtanUp = N3.frac (11307915195) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G011082F01AtanH0 = N3.frac (8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d5d36b4abae3ecac
  have hBridge7 : q11EdgeS002G011082F01AtanP6 = N3.frac (73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2eceef657903596b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (45231660779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45231660779 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (45231660779 : Int) * (8942453570407414109410055097899633842614795644271321244097338049372803010114328057030672628792184685187822736881705673221693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (404482026428625547823414003999895873357460710948087157151147050706120179461881392683133550343728286166734503936216683262083441840078847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanH0) = N3.frac (404482026428625547823414003999895873357460710948087157151147050706120179461881392683133550343728286166734503936216683262083441840078847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (45231660779 : Int) * (73334850215358017159722378326819900490260422660041806958920035999796402093061778920365189701834044380892324676792210994769985041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3317057068219848928206623678293819336801995231128175850324072656529258972538055973616251115393341649590152699105396101584830106505416406939 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanP6) = N3.frac (3317057068219848928206623678293819336801995231128175850324072656529258972538055973616251115393341649590152699105396101584830106505416406939) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3317057068219848928206623678293819336801995231128175850324072656529258972538055973616251115393341649590152699105396101584830106505416406939 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3317057068219848928206623678293819336801995231128175850324072656529258972538055973616251115393341649590152699105396101584830106505416406939 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanP6) / (13 : Rat)) = N3.frac (3317057068219848928206623678293819336801995231128175850324072656529258972538055973616251115393341649590152699105396101584830106505416406939) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((404482026428625547823414003999895873357460710948087157151147050706120179461881392683133550343728286166734503936216683262083441840078847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3317057068219848928206623678293819336801995231128175850324072656529258972538055973616251115393341649590152699105396101584830106505416406939 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanH0) - ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanP6) / (13 : Rat))) = N3.frac (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((404482026428625547823414003999895873357460710948087157151147050706120179461881392683133550343728286166734503936216683262083441840078847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3317057068219848928206623678293819336801995231128175850324072656529258972538055973616251115393341649590152699105396101584830106505416406939 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6356853949154959125436281758303566452187067909362541903299430128521253898675170370216843826100275234664076022794540192660945396858052335388981927908712522211571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanH0) + ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanP6) / (13 : Rat))) = N3.frac (6356853949154959125436281758303566452187067909362541903299430128521253898675170370216843826100275234664076022794540192660945396858052335388981927908712522211571) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11307915195 : Int) * 1099511627776 - (45231660779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G011082F01AtanUp - q11EdgeS002G011082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6356853949154959125436281758303566452187067909362541903299430128521253898675170370216843826100275234664076022794540192660945396858052335388981927908712522211571 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanH0) + ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F01AtanUp - q11EdgeS002G011082F01AtanDown)) = N3.frac (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082F01AtanSeries.lo = N3.frac (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daf6e51e5c515ff6
  have hBridge52 : q11EdgeS002G011082F01AtanSeries.hi = N3.frac (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b0efc154296c7ed
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanH0) - ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanP6) / (13 : Rat))) = q11EdgeS002G011082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanH0) + ((q11EdgeS002G011082F01AtanDown * q11EdgeS002G011082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F01AtanUp - q11EdgeS002G011082F01AtanDown)) = q11EdgeS002G011082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_14e1f1d20b7a6f38 : q11EdgeS002G011082F01AtanShifted.lo = N3.frac (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d8b8bbad687c2ab : q11EdgeS002G011082F01AtanShifted.hi = N3.frac (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanShifted_exact : atanS q11EdgeS002G011082F01AtanReduced = q11EdgeS002G011082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082F01AtanReduced q11EdgeS002G011082F01AtanRatio q11EdgeS002G011082F01AtanIndex q11EdgeS002G011082F01AtanSeries q11EdgeS002G011082F01AtanShifted
    q11EdgeS002G011082F01AtanIndex_exact q11EdgeS002G011082F01AtanRatio_exact q11EdgeS002G011082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F01AtanSeries.lo = N3.frac (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daf6e51e5c515ff6
  have hBridge5 : q11EdgeS002G011082F01AtanSeries.hi = N3.frac (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b0efc154296c7ed
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082F01AtanSeries.lo) = N3.frac (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082F01AtanSeries.hi) = N3.frac (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082F01AtanShifted.lo = N3.frac (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14e1f1d20b7a6f38
  have hBridge17 : q11EdgeS002G011082F01AtanShifted.hi = N3.frac (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d8b8bbad687c2ab
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082F01AtanSeries.lo) = q11EdgeS002G011082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082F01AtanSeries.hi) = q11EdgeS002G011082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_79dd07577b5b5faf : q11EdgeS002G011082F01AtanPositive.lo = N3.frac (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c367fd766ed51dd : q11EdgeS002G011082F01AtanPositive.hi = N3.frac (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F01AtanPositive_exact : atanP q11EdgeS002G011082F01AtanMagnitude = q11EdgeS002G011082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082F01AtanMagnitude q11EdgeS002G011082F01AtanReduced q11EdgeS002G011082F01AtanShifted q11EdgeS002G011082F01AtanPositive
    q11EdgeS002G011082F01AtanReduced_exact q11EdgeS002G011082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F01AtanMagnitude = N3.frac (305708585652463045061) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (1 : Int) * 12576226293750000000 < (305708585652463045061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293132359358713045060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082F01AtanShifted.lo = N3.frac (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_14e1f1d20b7a6f38
  have hBridge24 : q11EdgeS002G011082F01AtanShifted.hi = N3.frac (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4d8b8bbad687c2ab
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6356853949295578288885265628366150499403101085604987506635773754011704623921495240191980168458594423076571018635434596773309158186377789453455468720334363189491 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F01AtanShifted.hi) = N3.frac (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6356853949154959102449076275540013379715165818786373899261603176802995255929346860469079146411547337503455793118682561001187192057657351406109289826176822124301 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F01AtanShifted.lo) = N3.frac (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082F01AtanPositive.lo = N3.frac (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79dd07577b5b5faf
  have hBridge46 : q11EdgeS002G011082F01AtanPositive.hi = N3.frac (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c367fd766ed51dd
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F01AtanShifted.hi) = q11EdgeS002G011082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F01AtanShifted.lo) = q11EdgeS002G011082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082F01AtanValue_exact : atanI q11EdgeS002G011082F01AtanArgument = q11EdgeS002G011082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082F01AtanArgument q11EdgeS002G011082F01AtanMagnitude q11EdgeS002G011082F01AtanPositive q11EdgeS002G011082F01AtanValue
    q11EdgeS002G011082F01AtanMagnitude_exact q11EdgeS002G011082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F01AtanArgument = N3.frac (305708585652463045061) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (0 : Int) * 12576226293750000000 ≤ (305708585652463045061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305708585652463045061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F01AtanPositive.lo = N3.frac (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79dd07577b5b5faf
  have hBridge10 : q11EdgeS002G011082F01AtanPositive.hi = N3.frac (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c367fd766ed51dd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1681902655174 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2803880668477969174962857437819027623795522939399981119018440959882038042595328470325529859535252987244102749184192914190639337235004656053174733466080262080112748749737951232 rfl
  have hInt13 : (4511027228800322761527025029963678932653985373256871237125427601923350475821347846234612192796611335213630015875622052506822508623364689393664111697047177763223599089251468057 : Int) * 1099511627776 < ((1681902655174 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145116930175665035732025160052956452436449879880215949827056233635768894585642836168808166641154067933131064546325953781564489187183494548568937039188576319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G011082F01AtanPositive.lo) = N3.frac (1681902655174) 1099511627776 := root129_rdn_cert (1681902655174 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1681902655176 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2803881166766894450864228453321028320652645986062190329029723230440813475204788311419054418878838362739925681514900294885174649397491150611413076919575897785878453218101428223 rfl
  have hInt17 : (4511027228803004859671732736020800121889984186324406008111105795205403419020650183805192351102493133533308646190463133875164006940993427342521449243734792807179087156133280999 : Int) * 1099511627776 ≤ (1681902655176 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 145116431886739759830654144550955755579326833218006739815773963076993461976182995075283607297568692437308132215618573087029177024696999990330593585692940614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G011082F01AtanPositive.hi) = N3.frac (1681902655176) 1099511627776 := root129_rup_cert (1681902655176 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082F01AtanValue.lo = N3.frac (840951327587) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G011082F01AtanValue.hi = N3.frac (210237831897) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1681902655174 : Int) * 549755813888 = (840951327587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082F01AtanPositive.lo) = q11EdgeS002G011082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1681902655176 : Int) * 137438953472 = (210237831897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082F01AtanPositive.hi) = q11EdgeS002G011082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082F01 : EV := ⟨⟨((1811706629725 : Rat) / 1099511627776), ((1811706629731 : Rat) / 1099511627776)⟩, ⟨((2991195937999 : Rat) / 2199023255552), ((2991195938001 : Rat) / 2199023255552)⟩, ⟨((840951327587 : Rat) / 549755813888), ((210237831897 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G011082F01AtU_exact : edge q11EdgeS002G011082F01U q11EdgeS002G011082Y = q11EdgeS002G011082F01 := by
  refine q11Edge082_exact q11EdgeS002G011082F01U q11EdgeS002G011082Y q11EdgeS002G011082F01LogArgument q11EdgeS002G011082F01AtanArgument q11EdgeS002G011082F01LogValue q11EdgeS002G011082F01AtanValue q11EdgeS002G011082F01
    q11EdgeS002G011082F01LogArgument_exact q11EdgeS002G011082F01AtanArgument_exact q11EdgeS002G011082F01LogValue_exact q11EdgeS002G011082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F01U = N3.frac (305708585652463045061) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (305708585652463045061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305708585652463045061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082F01LogValue.lo = N3.frac (2991195937999) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G011082F01LogValue.hi = N3.frac (2991195938001) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2991195937999 : Int) * (2199023255552 : Int) = (2991195937999 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.lo) = N3.frac (2991195937999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2991195938001 : Int) * (2199023255552 : Int) = (2991195938001 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.hi) = N3.frac (2991195938001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082F01AtanValue.lo = N3.frac (840951327587) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G011082F01AtanValue.hi = N3.frac (210237831897) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2991195937999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792172682447 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.lo) - (1 : Rat)) = N3.frac (792172682447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (305708585652463045061 : Int) * (792172682447 : Int) * (172647617212574250553720176640000 : Int) = (242173990343390108098510204744267 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.lo) - (1 : Rat))) = N3.frac (242173990343390108098510204744267) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (840951327587 : Int) * (539523803789294532980375552 : Int) = (132199927472044989258515625 : Int) * 15702209312855689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082F01AtanValue.lo) = N3.frac (132199927472044989258515625) (539523803789294532980375552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((242173990343390108098510204744267 : Int) * 539523803789294532980375552 + (132199927472044989258515625 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (284477967134444504661235204744267 : Int) * 172647617212574250553720176640000 * 539523803789294532980375552 := rfl
  have hBridge57 : ((q11EdgeS002G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F01AtanValue.lo)) = N3.frac (284477967134444504661235204744267) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2991195938001 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (792172682449 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.hi) - (1 : Rat)) = N3.frac (792172682449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (305708585652463045061 : Int) * (792172682449 : Int) * (172647617212574250553720176640000 : Int) = (242173990344001525269815130834389 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.hi) - (1 : Rat))) = N3.frac (242173990344001525269815130834389) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (210237831897 : Int) * (134880950947323633245093888 : Int) = (33049981868050548021796875 : Int) * 15702209312855689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082F01AtanValue.hi) = N3.frac (33049981868050548021796875) (134880950947323633245093888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((242173990344001525269815130834389 : Int) * 134880950947323633245093888 + (33049981868050548021796875 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (284477967135106226737715130834389 : Int) * 172647617212574250553720176640000 * 134880950947323633245093888 := rfl
  have hBridge77 : ((q11EdgeS002G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F01AtanValue.hi)) = N3.frac (284477967135106226737715130834389) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1811706629725 : Int) * 172647617212574250553720176640000 ≤ (284477967134444504661235204744267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155713195614643133979572349960192 rfl
  have hInt80 : (284477967134444504661235204744267 : Int) * 1099511627776 < ((1811706629725 : Int)+1) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16934421597931116574147826679807 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F01AtanValue.lo))) = N3.frac (1811706629725) 1099511627776 := root129_rdn_cert (1811706629725 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1811706629731 : Int)-1) * 172647617212574250553720176640000 < (284477967135106226737715130834389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20046226997530180749182961188863 rfl
  have hInt84 : (284477967135106226737715130834389 : Int) * 1099511627776 ≤ (1811706629731 : Int) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152601390215044069804537215451136 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F01AtanValue.hi))) = N3.frac (1811706629731) 1099511627776 := root129_rup_cert (1811706629731 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082F01.g.lo = N3.frac (1811706629725) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1811706629725 : Int) * 1099511627776 = (1811706629725 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F01AtanValue.lo))) = q11EdgeS002G011082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082F01.g.hi = N3.frac (1811706629731) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1811706629731 : Int) * 1099511627776 = (1811706629731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F01AtanValue.hi))) = q11EdgeS002G011082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082F01.l.lo = N3.frac (2991195937999) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2991195937999 : Int) * 2199023255552 = (2991195937999 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.lo) = q11EdgeS002G011082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082F01.l.hi = N3.frac (2991195938001) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2991195938001 : Int) * 2199023255552 = (2991195938001 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F01LogValue.hi) = q11EdgeS002G011082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082F01.a.lo = N3.frac (840951327587) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (840951327587 : Int) * 549755813888 = (840951327587 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G011082F01AtanValue.lo = q11EdgeS002G011082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082F01.a.hi = N3.frac (210237831897) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (210237831897 : Int) * 137438953472 = (210237831897 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G011082F01AtanValue.hi = q11EdgeS002G011082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082F01_exact : edge (q11EdgeS002G011082X + frequencyEdge 1) q11EdgeS002G011082Y = q11EdgeS002G011082F01 := by
  rw [q11EdgeS002G011082F01U_exact]
  exact q11EdgeS002G011082F01AtU_exact

end Li2Lean.P0.Q11Data
end
