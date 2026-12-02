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
def q11EdgeS002G011082F03U : Rat := ((462730678781019935061 : Rat) / 78511046564278445000)
def q11EdgeS002G011082F03LogArgument : Rat := ((214277842552935061635866204178688657073721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082F03AtanArgument : Rat := ((154243559593673311687 : Rat) / 4192075431250000000)
theorem q11EdgeS002G011082F03U_exact : q11EdgeS002G011082X + frequencyEdge 3 = q11EdgeS002G011082F03U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 2 + (7 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (462730678781019935061 : Int) * 78511046564278445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G011082X + frequencyEdge 3) = N3.frac (462730678781019935061) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082F03U = N3.frac (462730678781019935061) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (462730678781019935061 : Int) * 78511046564278445000 = (462730678781019935061 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X + frequencyEdge 3) = q11EdgeS002G011082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082F03LogArgument_exact : q11EdgeS002G011082F03U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082F03LogArgument := by
  have hBridge1 : q11EdgeS002G011082F03U = N3.frac (462730678781019935061) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462730678781019935061 : Int) * (462730678781019935061 : Int) * (6163984432618298222817103491618025000000 : Int) = (214119681085143452774577141678688657073721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082F03U * q11EdgeS002G011082F03U) = N3.frac (214119681085143452774577141678688657073721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03U ^ 2) = (q11EdgeS002G011082F03U * q11EdgeS002G011082F03U) := pow_two q11EdgeS002G011082F03U
  have hBridge8 : (q11EdgeS002G011082F03U ^ 2) = N3.frac (214119681085143452774577141678688657073721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214119681085143452774577141678688657073721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (214277842552935061635866204178688657073721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082F03U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (214277842552935061635866204178688657073721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082F03LogArgument = N3.frac (214277842552935061635866204178688657073721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214277842552935061635866204178688657073721 : Int) * 6163984432618298222817103491618025000000 = (214277842552935061635866204178688657073721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082F03U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082F03AtanArgument_exact : q11EdgeS002G011082F03U / q11EdgeS002G011082Y = q11EdgeS002G011082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G011082F03U = N3.frac (462730678781019935061) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (462730678781019935061 : Int) * 15702209312855689 * (4192075431250000000 : Int) = (154243559593673311687 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082F03U / q11EdgeS002G011082Y) = N3.frac (154243559593673311687) (4192075431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082F03AtanArgument = N3.frac (154243559593673311687) (4192075431250000000) := rfl
  have hInt10 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (154243559593673311687 : Int) * 4192075431250000000 = (154243559593673311687 : Int) * 4192075431250000000 := rfl
  have hBridge13 : (q11EdgeS002G011082F03U / q11EdgeS002G011082Y) = q11EdgeS002G011082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082F03LogK : Int := 5
def q11EdgeS002G011082F03LogDown : Rat := ((1194443413779 : Rat) / 1099511627776)
def q11EdgeS002G011082F03LogUp : Rat := ((298610853445 : Rat) / 274877906944)
def q11EdgeS002G011082F03LogY : Rat := ((94931786003 : Rat) / 2293955041555)
theorem q11EdgeS002G011082F03LogK_exact : logRed q11EdgeS002G011082F03LogArgument = q11EdgeS002G011082F03LogK := by
  have hBridge1 : q11EdgeS002G011082F03LogArgument = N3.frac (214277842552935061635866204178688657073721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1911113766775242757076577086090305076681 : Int) * 214277842552935061635866204178688657073721 + (-66435815874353749268360127303765046039439 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082F03LogArgument.num = (214277842552935061635866204178688657073721 : Int) ∧ q11EdgeS002G011082F03LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (1911113766775242757076577086090305076681) (-66435815874353749268360127303765046039439) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 214277842552935061635866204178688657073721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (214277842552935061635866204178688657073721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 214277842552935061635866204178688657073721 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (214277842552935061635866204178688657073721 : Int) * 1 * (197247501843785543130147311731776800000000 : Int) = (214277842552935061635866204178688657073721 : Int) * 6163984432618298222817103491618025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082F03LogArgument / pow2z (5 : Int)) = N3.frac (214277842552935061635866204178688657073721) (197247501843785543130147311731776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (197247501843785543130147311731776800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197247501843785543130147311731776799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (214277842552935061635866204178688657073721 : Int) * 3 ≤ (4 : Int) * 197247501843785543130147311731776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146156479716336987612990634391041228778837 rfl
  have hBridge42 : (q11EdgeS002G011082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (197247501843785543130147311731776800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197247501843785543130147311731776799999999 rfl
  have hInt45 : (2 : Int) * 197247501843785543130147311731776800000000 ≤ (214277842552935061635866204178688657073721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248338523971234098647303989072512371221163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G011082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G011082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 214277842552935061635866204178688657073721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G011082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G011082F03LogDown_exact : rdn (q11EdgeS002G011082F03LogArgument / pow2z q11EdgeS002G011082F03LogK) = q11EdgeS002G011082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogArgument = N3.frac (214277842552935061635866204178688657073721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197247501843785543130147311731776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214277842552935061635866204178688657073721 : Int) * 1 * (197247501843785543130147311731776800000000 : Int) = (214277842552935061635866204178688657073721 : Int) * 6163984432618298222817103491618025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F03LogArgument / pow2z q11EdgeS002G011082F03LogK) = N3.frac (214277842552935061635866204178688657073721) (197247501843785543130147311731776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197247501843785543130147311731776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1194443413779 : Int) * 197247501843785543130147311731776800000000 ≤ (214277842552935061635866204178688657073721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36268152933343224193161122961906343274496 rfl
  have hInt18 : (214277842552935061635866204178688657073721 : Int) * 1099511627776 < ((1194443413779 : Int)+1) * 197247501843785543130147311731776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160979348910442318936986188769870456725503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082F03LogArgument / pow2z q11EdgeS002G011082F03LogK)) = N3.frac (1194443413779) 1099511627776 := root129_rdn_cert (1194443413779 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F03LogDown = N3.frac (1194443413779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194443413779 : Int) * 1099511627776 = (1194443413779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082F03LogArgument / pow2z q11EdgeS002G011082F03LogK)) = q11EdgeS002G011082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F03LogUp_exact : rup (q11EdgeS002G011082F03LogArgument / pow2z q11EdgeS002G011082F03LogK) = q11EdgeS002G011082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogArgument = N3.frac (214277842552935061635866204178688657073721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (197247501843785543130147311731776800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214277842552935061635866204178688657073721 : Int) * 1 * (197247501843785543130147311731776800000000 : Int) = (214277842552935061635866204178688657073721 : Int) * 6163984432618298222817103491618025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F03LogArgument / pow2z q11EdgeS002G011082F03LogK) = N3.frac (214277842552935061635866204178688657073721) (197247501843785543130147311731776800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (197247501843785543130147311731776800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1194443413780 : Int)-1) * 197247501843785543130147311731776800000000 < (214277842552935061635866204178688657073721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36268152933343224193161122961906343274495 rfl
  have hInt18 : (214277842552935061635866204178688657073721 : Int) * 1099511627776 ≤ (1194443413780 : Int) * 197247501843785543130147311731776800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160979348910442318936986188769870456725504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082F03LogArgument / pow2z q11EdgeS002G011082F03LogK)) = N3.frac (1194443413780) 1099511627776 := root129_rup_cert (1194443413780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F03LogUp = N3.frac (298610853445) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1194443413780 : Int) * 274877906944 = (298610853445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082F03LogArgument / pow2z q11EdgeS002G011082F03LogK)) = q11EdgeS002G011082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F03LogY_exact : logCoordinate q11EdgeS002G011082F03LogDown = q11EdgeS002G011082F03LogY := by
  have hBridge1 : q11EdgeS002G011082F03LogDown = N3.frac (1194443413779) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1194443413779 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (94931786003 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082F03LogDown - (1 : Rat)) = N3.frac (94931786003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1194443413779 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2293955041555 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082F03LogDown + (1 : Rat)) = N3.frac (2293955041555) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94931786003 : Int) * 1099511627776 * (2293955041555 : Int) = (94931786003 : Int) * 1099511627776 * (2293955041555 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082F03LogDown - (1 : Rat)) / (q11EdgeS002G011082F03LogDown + (1 : Rat))) = N3.frac (94931786003) (2293955041555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082F03LogDown = ((q11EdgeS002G011082F03LogDown - (1 : Rat)) / (q11EdgeS002G011082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082F03LogDown = N3.frac (94931786003) (2293955041555) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt23 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94931786003 : Int) * 2293955041555 = (94931786003 : Int) * 2293955041555 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082F03LogDown = q11EdgeS002G011082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082F03LogH0 : Rat := ((2797888235922533470953561490568897086574750680317315188098908814820776249566022555647065767106300855899763999847438717583346012 : Rat) / 2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125)
def q11EdgeS002G011082F03LogH1 : Rat := ((177311855453593375629242888016140013945774180211161596767634917323660622449164563999561849786127525543 : Rat) / 531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125)
def q11EdgeS002G011082F03LogH2 : Rat := ((20221077281020229167874937825702059807146043714693906700602816409134321584352 : Rat) / 100981692864333094846305274271300675506822729141384844864547470364448799578125)
def q11EdgeS002G011082F03LogH3 : Rat := ((2745071836183992583006665466833959714332537128302303 : Rat) / 19189905799302408789500192927069642816369717676133125)
def q11EdgeS002G011082F03LogH4 : Rat := ((57965635455375094025442356 : Rat) / 520960743534884575904984475)
def q11EdgeS002G011082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F03LogP1 : Rat := ((9012043993719386716009 : Rat) / 5262229732675601776818025)
def q11EdgeS002G011082F03LogP2 : Rat := ((81216936944733673514823328015044213616888081 : Rat) / 27691061759455135338384116777878272462293964900625)
def q11EdgeS002G011082F03LogP3 : Rat := ((731930608781073260937068753011195353278051899110138429652683988729 : Rat) / 145716728519961175824394335167822042578387776538794869934411934147833765625)
def q11EdgeS002G011082F03LogP4 : Rat := ((6596190846684845490318316438222502377502353031324023429107832091257696756001410479862561 : Rat) / 766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625)
def q11EdgeS002G011082F03LogP5 : Rat := ((59445162101292957836521559516823925215152866689906618731756855071126412213809355282417667572926397583458439049 : Rat) / 4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625)
def q11EdgeS002G011082F03LogP6 : Rat := ((535722416070632518150498203209438383858434829175912566605444732676628179383793819719109699224282213386345312472127922625197399035441 : Rat) / 21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625)
theorem q11EdgeS002G011082F03LogH6_exact : hsum (q11EdgeS002G011082F03LogY ^ 2) 6 0 = q11EdgeS002G011082F03LogH6 := by
  have hBridge1 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt2 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge6 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge8 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082F03LogH5_exact : hsum (q11EdgeS002G011082F03LogY ^ 2) 5 1 = q11EdgeS002G011082F03LogH5 := by
  have hBridge1 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt2 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge6 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge8 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9012043993719386716009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5262229732675601776818025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH6)) = q11EdgeS002G011082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 5 0 q11EdgeS002G011082F03LogH6 q11EdgeS002G011082F03LogH5 q11EdgeS002G011082F03LogH6_exact hBridge32
theorem q11EdgeS002G011082F03LogH4_exact : hsum (q11EdgeS002G011082F03LogY ^ 2) 4 2 = q11EdgeS002G011082F03LogH4 := by
  have hBridge1 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt2 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge6 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge8 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogH4 = N3.frac (57965635455375094025442356) (520960743534884575904984475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57884527059431619544998275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9012043993719386716009 : Int) * (1 : Int) * (57884527059431619544998275 : Int) = (9012043993719386716009 : Int) * 5262229732675601776818025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH5) = N3.frac (9012043993719386716009) (57884527059431619544998275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57884527059431619544998275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (520960743534884575904984475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57884527059431619544998275 + (9012043993719386716009 : Int) * 9) * (520960743534884575904984475 : Int) = (57965635455375094025442356 : Int) * 9 * 57884527059431619544998275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH5)) = N3.frac (57965635455375094025442356) (520960743534884575904984475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (520960743534884575904984475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (520960743534884575904984475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57965635455375094025442356 : Int) * 520960743534884575904984475 = (57965635455375094025442356 : Int) * 520960743534884575904984475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH5)) = q11EdgeS002G011082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 4 1 q11EdgeS002G011082F03LogH5 q11EdgeS002G011082F03LogH4 q11EdgeS002G011082F03LogH5_exact hBridge32
theorem q11EdgeS002G011082F03LogH3_exact : hsum (q11EdgeS002G011082F03LogY ^ 2) 3 3 = q11EdgeS002G011082F03LogH3 := by
  have hBridge1 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt2 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge6 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge8 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogH3 = N3.frac (2745071836183992583006665466833959714332537128302303) (19189905799302408789500192927069642816369717676133125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F03LogH4 = N3.frac (57965635455375094025442356) (520960743534884575904984475) := rfl
  have hInt19 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (520960743534884575904984475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2741415114186058398500027561009948973767102525161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9012043993719386716009 : Int) * (57965635455375094025442356 : Int) * (2741415114186058398500027561009948973767102525161875 : Int) = (522388856847740643805415117715820080776371877204 : Int) * 5262229732675601776818025 * 520960743534884575904984475 := rfl
  have hBridge23 : ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH4) = N3.frac (522388856847740643805415117715820080776371877204) (2741415114186058398500027561009948973767102525161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2741415114186058398500027561009948973767102525161875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19189905799302408789500192927069642816369717676133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2741415114186058398500027561009948973767102525161875 + (522388856847740643805415117715820080776371877204 : Int) * 7) * (19189905799302408789500192927069642816369717676133125 : Int) = (2745071836183992583006665466833959714332537128302303 : Int) * 7 * 2741415114186058398500027561009948973767102525161875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH4)) = N3.frac (2745071836183992583006665466833959714332537128302303) (19189905799302408789500192927069642816369717676133125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19189905799302408789500192927069642816369717676133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19189905799302408789500192927069642816369717676133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2745071836183992583006665466833959714332537128302303 : Int) * 19189905799302408789500192927069642816369717676133125 = (2745071836183992583006665466833959714332537128302303 : Int) * 19189905799302408789500192927069642816369717676133125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH4)) = q11EdgeS002G011082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 3 2 q11EdgeS002G011082F03LogH4 q11EdgeS002G011082F03LogH3 q11EdgeS002G011082F03LogH4_exact hBridge32
theorem q11EdgeS002G011082F03LogH2_exact : hsum (q11EdgeS002G011082F03LogY ^ 2) 2 4 = q11EdgeS002G011082F03LogH2 := by
  have hBridge1 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt2 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge6 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge8 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogH2 = N3.frac (20221077281020229167874937825702059807146043714693906700602816409134321584352) (100981692864333094846305274271300675506822729141384844864547470364448799578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F03LogH3 = N3.frac (2745071836183992583006665466833959714332537128302303) (19189905799302408789500192927069642816369717676133125) := rfl
  have hInt19 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19189905799302408789500192927069642816369717676133125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100981692864333094846305274271300675506822729141384844864547470364448799578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9012043993719386716009 : Int) * (2745071836183992583006665466833959714332537128302303 : Int) * (100981692864333094846305274271300675506822729141384844864547470364448799578125 : Int) = (24738708153610198613882971441924705781497886416937727693322336244561668727 : Int) * 5262229732675601776818025 * 19189905799302408789500192927069642816369717676133125 := rfl
  have hBridge23 : ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH3) = N3.frac (24738708153610198613882971441924705781497886416937727693322336244561668727) (100981692864333094846305274271300675506822729141384844864547470364448799578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100981692864333094846305274271300675506822729141384844864547470364448799578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100981692864333094846305274271300675506822729141384844864547470364448799578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100981692864333094846305274271300675506822729141384844864547470364448799578125 + (24738708153610198613882971441924705781497886416937727693322336244561668727 : Int) * 5) * (100981692864333094846305274271300675506822729141384844864547470364448799578125 : Int) = (20221077281020229167874937825702059807146043714693906700602816409134321584352 : Int) * 5 * 100981692864333094846305274271300675506822729141384844864547470364448799578125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH3)) = N3.frac (20221077281020229167874937825702059807146043714693906700602816409134321584352) (100981692864333094846305274271300675506822729141384844864547470364448799578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100981692864333094846305274271300675506822729141384844864547470364448799578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100981692864333094846305274271300675506822729141384844864547470364448799578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20221077281020229167874937825702059807146043714693906700602816409134321584352 : Int) * 100981692864333094846305274271300675506822729141384844864547470364448799578125 = (20221077281020229167874937825702059807146043714693906700602816409134321584352 : Int) * 100981692864333094846305274271300675506822729141384844864547470364448799578125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH3)) = q11EdgeS002G011082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 2 3 q11EdgeS002G011082F03LogH3 q11EdgeS002G011082F03LogH2 q11EdgeS002G011082F03LogH3_exact hBridge32
theorem q11EdgeS002G011082F03LogH1_exact : hsum (q11EdgeS002G011082F03LogY ^ 2) 1 5 = q11EdgeS002G011082F03LogH1 := by
  have hBridge1 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt2 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge6 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge8 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogH1 = N3.frac (177311855453593375629242888016140013945774180211161596767634917323660622449164563999561849786127525543) (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F03LogH2 = N3.frac (20221077281020229167874937825702059807146043714693906700602816409134321584352) (100981692864333094846305274271300675506822729141384844864547470364448799578125) := rfl
  have hInt19 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100981692864333094846305274271300675506822729141384844864547470364448799578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9012043993719386716009 : Int) * (20221077281020229167874937825702059807146043714693906700602816409134321584352 : Int) * (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 : Int) = (182233238056953903563188063493540875376364101372252331973440465978810093641613161752673111162291168 : Int) * 5262229732675601776818025 * 100981692864333094846305274271300675506822729141384844864547470364448799578125 := rfl
  have hBridge23 : ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH2) = N3.frac (182233238056953903563188063493540875376364101372252331973440465978810093641613161752673111162291168) (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 + (182233238056953903563188063493540875376364101372252331973440465978810093641613161752673111162291168 : Int) * 3) * (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 : Int) = (177311855453593375629242888016140013945774180211161596767634917323660622449164563999561849786127525543 : Int) * 3 * 531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH2)) = N3.frac (177311855453593375629242888016140013945774180211161596767634917323660622449164563999561849786127525543) (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177311855453593375629242888016140013945774180211161596767634917323660622449164563999561849786127525543 : Int) * 531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 = (177311855453593375629242888016140013945774180211161596767634917323660622449164563999561849786127525543 : Int) * 531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH2)) = q11EdgeS002G011082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 1 4 q11EdgeS002G011082F03LogH2 q11EdgeS002G011082F03LogH1 q11EdgeS002G011082F03LogH2_exact hBridge32
theorem q11EdgeS002G011082F03LogH0_exact : hsum (q11EdgeS002G011082F03LogY ^ 2) 0 6 = q11EdgeS002G011082F03LogH0 := by
  have hBridge1 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt2 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge6 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge8 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F03LogH0 = N3.frac (2797888235922533470953561490568897086574750680317315188098908814820776249566022555647065767106300855899763999847438717583346012) (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F03LogH1 = N3.frac (177311855453593375629242888016140013945774180211161596767634917323660622449164563999561849786127525543) (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125) := rfl
  have hInt19 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9012043993719386716009 : Int) * (177311855453593375629242888016140013945774180211161596767634917323660622449164563999561849786127525543 : Int) * (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 : Int) = (1597942241955796264508333999676184114883900334127288289407264168749632901944942895398848741238298006934270852804660034517887 : Int) * 5262229732675601776818025 * 531388866646609265177039099857939419211193448329368033306984430573045437066568852513427530024895703125 := rfl
  have hBridge23 : ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH1) = N3.frac (1597942241955796264508333999676184114883900334127288289407264168749632901944942895398848741238298006934270852804660034517887) (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 + (1597942241955796264508333999676184114883900334127288289407264168749632901944942895398848741238298006934270852804660034517887 : Int) * 1) * (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 : Int) = (2797888235922533470953561490568897086574750680317315188098908814820776249566022555647065767106300855899763999847438717583346012 : Int) * 1 * 2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH1)) = N3.frac (2797888235922533470953561490568897086574750680317315188098908814820776249566022555647065767106300855899763999847438717583346012) (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2797888235922533470953561490568897086574750680317315188098908814820776249566022555647065767106300855899763999847438717583346012 : Int) * 2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 = (2797888235922533470953561490568897086574750680317315188098908814820776249566022555647065767106300855899763999847438717583346012 : Int) * 2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F03LogY ^ 2) * q11EdgeS002G011082F03LogH1)) = q11EdgeS002G011082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 0 5 q11EdgeS002G011082F03LogH1 q11EdgeS002G011082F03LogH0 q11EdgeS002G011082F03LogH1_exact hBridge32
theorem q11EdgeS002G011082F03LogP0_exact : (q11EdgeS002G011082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F03LogP0 := by
  have hBridge1 : q11EdgeS002G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082F03LogP1_exact : (q11EdgeS002G011082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F03LogP1 := by
  have hBridge1 : q11EdgeS002G011082F03LogP1 = N3.frac (9012043993719386716009) (5262229732675601776818025) := rfl
  have hBridge2 : q11EdgeS002G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt4 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge8 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge10 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9012043993719386716009 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 1 * 5262229732675601776818025 := rfl
  have hBridge15 : (q11EdgeS002G011082F03LogP0 * (q11EdgeS002G011082F03LogY ^ 2)) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9012043993719386716009 : Int) * 5262229732675601776818025 = (9012043993719386716009 : Int) * 5262229732675601776818025 := rfl
  have hBridge19 : (q11EdgeS002G011082F03LogP0 * (q11EdgeS002G011082F03LogY ^ 2)) = q11EdgeS002G011082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 0 q11EdgeS002G011082F03LogP0 q11EdgeS002G011082F03LogP1 q11EdgeS002G011082F03LogP0_exact hBridge19
theorem q11EdgeS002G011082F03LogP2_exact : (q11EdgeS002G011082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F03LogP2 := by
  have hBridge1 : q11EdgeS002G011082F03LogP2 = N3.frac (81216936944733673514823328015044213616888081) (27691061759455135338384116777878272462293964900625) := rfl
  have hBridge2 : q11EdgeS002G011082F03LogP1 = N3.frac (9012043993719386716009) (5262229732675601776818025) := rfl
  have hBridge3 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt4 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge8 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge10 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge9.trans hBridge8
  have hInt11 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27691061759455135338384116777878272462293964900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9012043993719386716009 : Int) * (9012043993719386716009 : Int) * (27691061759455135338384116777878272462293964900625 : Int) = (81216936944733673514823328015044213616888081 : Int) * 5262229732675601776818025 * 5262229732675601776818025 := rfl
  have hBridge15 : (q11EdgeS002G011082F03LogP1 * (q11EdgeS002G011082F03LogY ^ 2)) = N3.frac (81216936944733673514823328015044213616888081) (27691061759455135338384116777878272462293964900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27691061759455135338384116777878272462293964900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27691061759455135338384116777878272462293964900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81216936944733673514823328015044213616888081 : Int) * 27691061759455135338384116777878272462293964900625 = (81216936944733673514823328015044213616888081 : Int) * 27691061759455135338384116777878272462293964900625 := rfl
  have hBridge19 : (q11EdgeS002G011082F03LogP1 * (q11EdgeS002G011082F03LogY ^ 2)) = q11EdgeS002G011082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 1 q11EdgeS002G011082F03LogP1 q11EdgeS002G011082F03LogP2 q11EdgeS002G011082F03LogP1_exact hBridge19
theorem q11EdgeS002G011082F03LogP3_exact : (q11EdgeS002G011082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F03LogP3 := by
  have hBridge1 : q11EdgeS002G011082F03LogP3 = N3.frac (731930608781073260937068753011195353278051899110138429652683988729) (145716728519961175824394335167822042578387776538794869934411934147833765625) := rfl
  have hBridge2 : q11EdgeS002G011082F03LogP2 = N3.frac (81216936944733673514823328015044213616888081) (27691061759455135338384116777878272462293964900625) := rfl
  have hBridge3 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt4 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge8 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge10 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge9.trans hBridge8
  have hInt11 : (27691061759455135338384116777878272462293964900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (145716728519961175824394335167822042578387776538794869934411934147833765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81216936944733673514823328015044213616888081 : Int) * (9012043993719386716009 : Int) * (145716728519961175824394335167822042578387776538794869934411934147833765625 : Int) = (731930608781073260937068753011195353278051899110138429652683988729 : Int) * 27691061759455135338384116777878272462293964900625 * 5262229732675601776818025 := rfl
  have hBridge15 : (q11EdgeS002G011082F03LogP2 * (q11EdgeS002G011082F03LogY ^ 2)) = N3.frac (731930608781073260937068753011195353278051899110138429652683988729) (145716728519961175824394335167822042578387776538794869934411934147833765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (145716728519961175824394335167822042578387776538794869934411934147833765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (145716728519961175824394335167822042578387776538794869934411934147833765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (731930608781073260937068753011195353278051899110138429652683988729 : Int) * 145716728519961175824394335167822042578387776538794869934411934147833765625 = (731930608781073260937068753011195353278051899110138429652683988729 : Int) * 145716728519961175824394335167822042578387776538794869934411934147833765625 := rfl
  have hBridge19 : (q11EdgeS002G011082F03LogP2 * (q11EdgeS002G011082F03LogY ^ 2)) = q11EdgeS002G011082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 2 q11EdgeS002G011082F03LogP2 q11EdgeS002G011082F03LogP3 q11EdgeS002G011082F03LogP2_exact hBridge19
theorem q11EdgeS002G011082F03LogP4_exact : (q11EdgeS002G011082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F03LogP4 := by
  have hBridge1 : q11EdgeS002G011082F03LogP4 = N3.frac (6596190846684845490318316438222502377502353031324023429107832091257696756001410479862561) (766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625) := rfl
  have hBridge2 : q11EdgeS002G011082F03LogP3 = N3.frac (731930608781073260937068753011195353278051899110138429652683988729) (145716728519961175824394335167822042578387776538794869934411934147833765625) := rfl
  have hBridge3 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt4 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge8 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge10 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge9.trans hBridge8
  have hInt11 : (145716728519961175824394335167822042578387776538794869934411934147833765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (731930608781073260937068753011195353278051899110138429652683988729 : Int) * (9012043993719386716009 : Int) * (766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625 : Int) = (6596190846684845490318316438222502377502353031324023429107832091257696756001410479862561 : Int) * 145716728519961175824394335167822042578387776538794869934411934147833765625 * 5262229732675601776818025 := rfl
  have hBridge15 : (q11EdgeS002G011082F03LogP3 * (q11EdgeS002G011082F03LogY ^ 2)) = N3.frac (6596190846684845490318316438222502377502353031324023429107832091257696756001410479862561) (766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6596190846684845490318316438222502377502353031324023429107832091257696756001410479862561 : Int) * 766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625 = (6596190846684845490318316438222502377502353031324023429107832091257696756001410479862561 : Int) * 766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625 := rfl
  have hBridge19 : (q11EdgeS002G011082F03LogP3 * (q11EdgeS002G011082F03LogY ^ 2)) = q11EdgeS002G011082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 3 q11EdgeS002G011082F03LogP3 q11EdgeS002G011082F03LogP4 q11EdgeS002G011082F03LogP3_exact hBridge19
theorem q11EdgeS002G011082F03LogP5_exact : (q11EdgeS002G011082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F03LogP5 := by
  have hBridge1 : q11EdgeS002G011082F03LogP5 = N3.frac (59445162101292957836521559516823925215152866689906618731756855071126412213809355282417667572926397583458439049) (4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625) := rfl
  have hBridge2 : q11EdgeS002G011082F03LogP4 = N3.frac (6596190846684845490318316438222502377502353031324023429107832091257696756001410479862561) (766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625) := rfl
  have hBridge3 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt4 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge8 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge10 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge9.trans hBridge8
  have hInt11 : (766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6596190846684845490318316438222502377502353031324023429107832091257696756001410479862561 : Int) * (9012043993719386716009 : Int) * (4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625 : Int) = (59445162101292957836521559516823925215152866689906618731756855071126412213809355282417667572926397583458439049 : Int) * 766794901365958535609003030098036679958432104371382443444421977738882304569363423540299466125390625 * 5262229732675601776818025 := rfl
  have hBridge15 : (q11EdgeS002G011082F03LogP4 * (q11EdgeS002G011082F03LogY ^ 2)) = N3.frac (59445162101292957836521559516823925215152866689906618731756855071126412213809355282417667572926397583458439049) (4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59445162101292957836521559516823925215152866689906618731756855071126412213809355282417667572926397583458439049 : Int) * 4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625 = (59445162101292957836521559516823925215152866689906618731756855071126412213809355282417667572926397583458439049 : Int) * 4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625 := rfl
  have hBridge19 : (q11EdgeS002G011082F03LogP4 * (q11EdgeS002G011082F03LogY ^ 2)) = q11EdgeS002G011082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 4 q11EdgeS002G011082F03LogP4 q11EdgeS002G011082F03LogP5 q11EdgeS002G011082F03LogP4_exact hBridge19
theorem q11EdgeS002G011082F03LogP6_exact : (q11EdgeS002G011082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F03LogP6 := by
  have hBridge1 : q11EdgeS002G011082F03LogP6 = N3.frac (535722416070632518150498203209438383858434829175912566605444732676628179383793819719109699224282213386345312472127922625197399035441) (21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625) := rfl
  have hBridge2 : q11EdgeS002G011082F03LogP5 = N3.frac (59445162101292957836521559516823925215152866689906618731756855071126412213809355282417667572926397583458439049) (4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625) := rfl
  have hBridge3 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hInt4 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge8 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge10 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge9.trans hBridge8
  have hInt11 : (4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59445162101292957836521559516823925215152866689906618731756855071126412213809355282417667572926397583458439049 : Int) * (9012043993719386716009 : Int) * (21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625 : Int) = (535722416070632518150498203209438383858434829175912566605444732676628179383793819719109699224282213386345312472127922625197399035441 : Int) * 4035050928832002416578720283649669411918999682515422654847765585356459764306028301228956592157377428416781715720972666015625 * 5262229732675601776818025 := rfl
  have hBridge15 : (q11EdgeS002G011082F03LogP5 * (q11EdgeS002G011082F03LogY ^ 2)) = N3.frac (535722416070632518150498203209438383858434829175912566605444732676628179383793819719109699224282213386345312472127922625197399035441) (21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (535722416070632518150498203209438383858434829175912566605444732676628179383793819719109699224282213386345312472127922625197399035441 : Int) * 21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625 = (535722416070632518150498203209438383858434829175912566605444732676628179383793819719109699224282213386345312472127922625197399035441 : Int) * 21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625 := rfl
  have hBridge19 : (q11EdgeS002G011082F03LogP5 * (q11EdgeS002G011082F03LogY ^ 2)) = q11EdgeS002G011082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03LogY ^ 2) 5 q11EdgeS002G011082F03LogP5 q11EdgeS002G011082F03LogP6 q11EdgeS002G011082F03LogP5_exact hBridge19
def q11EdgeS002G011082F03LogPositive : QI := ⟨((3901672108443 : Rat) / 1099511627776), ((3901672108445 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082F03LogPositive_exact : logPos q11EdgeS002G011082F03LogArgument q11EdgeS002G011082F03LogK = q11EdgeS002G011082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082F03LogArgument q11EdgeS002G011082F03LogK q11EdgeS002G011082F03LogDown q11EdgeS002G011082F03LogUp q11EdgeS002G011082F03LogY q11EdgeS002G011082F03LogH0 q11EdgeS002G011082F03LogP6 q11EdgeS002G011082F03LogPositive
    q11EdgeS002G011082F03LogDown_exact q11EdgeS002G011082F03LogUp_exact q11EdgeS002G011082F03LogY_exact q11EdgeS002G011082F03LogH0_exact q11EdgeS002G011082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F03LogDown = N3.frac (1194443413779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082F03LogUp = N3.frac (298610853445) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G011082F03LogY = N3.frac (94931786003) (2293955041555) := rfl
  have hBridge7 : q11EdgeS002G011082F03LogH0 = N3.frac (2797888235922533470953561490568897086574750680317315188098908814820776249566022555647065767106300855899763999847438717583346012) (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125) := rfl
  have hBridge8 : q11EdgeS002G011082F03LogP6 = N3.frac (535722416070632518150498203209438383858434829175912566605444732676628179383793819719109699224282213386345312472127922625197399035441) (21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1194443413779 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1194443413778 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2293955041555 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2293955041554 rfl
  have hInt15 : (0 : Int) * 2293955041555 ≤ (94931786003 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94931786003 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G011082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94931786003 : Int) * (2797888235922533470953561490568897086574750680317315188098908814820776249566022555647065767106300855899763999847438717583346012 : Int) * (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 : Int) = (265608527272909124750168315773388240950444395846962029572107304006376285722146574872558406597802389405212136051720376985278956927887470036 : Int) * 2293955041555 * 2796290293680577674689053156569220902459866779983187899809501550652026616664077612751666918365062557892829728994634057548828125 := rfl
  have hBridge21 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0) = N3.frac (265608527272909124750168315773388240950444395846962029572107304006376285722146574872558406597802389405212136051720376985278956927887470036) (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (265608527272909124750168315773388240950444395846962029572107304006376285722146574872558406597802389405212136051720376985278956927887470036 : Int) * (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 : Int) = (531217054545818249500336631546776481900888791693924059144214608012752571444293149745116813195604778810424272103440753970557913855774940072 : Int) * 1 * 6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) = N3.frac (531217054545818249500336631546776481900888791693924059144214608012752571444293149745116813195604778810424272103440753970557913855774940072) (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48708384623393599219639736356660789432098160826532515170351453122319165054659619071353040672641535087847862501330676919368757328941297800071770928906043701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94931786003 : Int) * (535722416070632518150498203209438383858434829175912566605444732676628179383793819719109699224282213386345312472127922625197399035441 : Int) * (48708384623393599219639736356660789432098160826532515170351453122319165054659619071353040672641535087847862501330676919368757328941297800071770928906043701171875 : Int) = (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323 : Int) * 2293955041555 * 21233364970560066726686514569467437895633863381569090217222181405324610446323241726359379645100934384361739510661103445292781968172759758867431640625 := rfl
  have hBridge31 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) = N3.frac (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323) (48708384623393599219639736356660789432098160826532515170351453122319165054659619071353040672641535087847862501330676919368757328941297800071770928906043701171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2293955041555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (94931786003 : Int) * (94931786003 : Int) * (5262229732675601776818025 : Int) = (9012043993719386716009 : Int) * 2293955041555 * 2293955041555 := rfl
  have hBridge36 : (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) = N3.frac (9012043993719386716009) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G011082F03LogY ^ 2) = (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogY) := pow_two q11EdgeS002G011082F03LogY
  have hBridge38 : (q11EdgeS002G011082F03LogY ^ 2) = N3.frac (9012043993719386716009) (5262229732675601776818025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5262229732675601776818025 - (9012043993719386716009 : Int) * 1) * (5262229732675601776818025 : Int) = (5253217688681882390102016 : Int) * 1 * 5262229732675601776818025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2)) = N3.frac (5253217688681882390102016) (5262229732675601776818025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48708384623393599219639736356660789432098160826532515170351453122319165054659619071353040672641535087847862501330676919368757328941297800071770928906043701171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5262229732675601776818025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48624967112682633741113899686086728440897592924056898865022936649824011813734122612646167020734797380897633487914362786702663255267214300066675372851200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5253217688681882390102016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323 : Int) * 5262229732675601776818025 * (48624967112682633741113899686086728440897592924056898865022936649824011813734122612646167020734797380897633487914362786702663255267214300066675372851200000000000 : Int) = (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323 : Int) * 48708384623393599219639736356660789432098160826532515170351453122319165054659619071353040672641535087847862501330676919368757328941297800071770928906043701171875 * (5253217688681882390102016 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))) = N3.frac (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323) (48624967112682633741113899686086728440897592924056898865022936649824011813734122612646167020734797380897633487914362786702663255267214300066675372851200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48624967112682633741113899686086728440897592924056898865022936649824011813734122612646167020734797380897633487914362786702663255267214300066675372851200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323 : Int) * (24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000 : Int) = (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323 : Int) * 1 * 48624967112682633741113899686086728440897592924056898865022936649824011813734122612646167020734797380897633487914362786702663255267214300066675372851200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2)))) = N3.frac (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323) (24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G011082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G011082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G011082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G011082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((298610853445 : Int) * 1099511627776 - (1194443413779 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G011082F03LogUp - q11EdgeS002G011082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1194443413779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1194443413779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1194443413779 : Int) = (1 : Int) * 1099511627776 * (1194443413779 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G011082F03LogUp - q11EdgeS002G011082F03LogDown) / q11EdgeS002G011082F03LogDown) = N3.frac (1) (1194443413779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10419635809860564373095835647018584665906627055155049756790629282105145388657311988424178647300313724478064318838792025721999268985831635728573294182400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((531217054545818249500336631546776481900888791693924059144214608012752571444293149745116813195604778810424272103440753970557913855774940072 : Int) * 24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000 - (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323 : Int) * 6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375) * (10419635809860564373095835647018584665906627055155049756790629282105145388657311988424178647300313724478064318838792025721999268985831635728573294182400000000000 : Int) = (862893886045015683066512134737452310862438400585757402933379540473175244767140552029101966352554582464332270988366701980031724022484243100467920951101225877361 : Int) * 6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 * 24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) = N3.frac (862893886045015683066512134737452310862438400585757402933379540473175244767140552029101966352554582464332270988366701980031724022484243100467920951101225877361) (10419635809860564373095835647018584665906627055155049756790629282105145388657311988424178647300313724478064318838792025721999268985831635728573294182400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G011082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10419635809860564373095835647018584665906627055155049756790629282105145388657311988424178647300313724478064318838792025721999268985831635728573294182400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (20350851191133914791202803998083173175598880967099706556231697816611612087221312477390973920508425243121219372732015675238279822237952413532369715200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((862893886045015683066512134737452310862438400585757402933379540473175244767140552029101966352554582464332270988366701980031724022484243100467920951101225877361 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 10419635809860564373095835647018584665906627055155049756790629282105145388657311988424178647300313724478064318838792025721999268985831635728573294182400000000000) * (20350851191133914791202803998083173175598880967099706556231697816611612087221312477390973920508425243121219372732015675238279822237952413532369715200000000000000000000 : Int) = (72216015246829059790995858134192306176766681162207778706009807679564458484821817552165251464849787330437425672201604682354612744624068460705671050128558752406241543317 : Int) * 10419635809860564373095835647018584665906627055155049756790629282105145388657311988424178647300313724478064318838792025721999268985831635728573294182400000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) + ((q11EdgeS002G011082F03LogK : Rat) * L2.lo)) = N3.frac (72216015246829059790995858134192306176766681162207778706009807679564458484821817552165251464849787330437425672201604682354612744624068460705671050128558752406241543317) (20350851191133914791202803998083173175598880967099706556231697816611612087221312477390973920508425243121219372732015675238279822237952413532369715200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1326135466709526374757651809620547139297207079747006332682443726813382140374566980344895464201858110388117276943118985091890816052742208183636601077760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((531217054545818249500336631546776481900888791693924059144214608012752571444293149745116813195604778810424272103440753970557913855774940072 : Int) * 24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000 + (50857085759427414345916108774914412446263104649849592615226563497101207724861811299848483536441254182471715165866214852696181460864683624732323 : Int) * 6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375) * (1326135466709526374757651809620547139297207079747006332682443726813382140374566980344895464201858110388117276943118985091890816052742208183636601077760000000000 : Int) = (109822858223911092483783627267757313664249480974305027238405176043814225540533906305653820247977270478931402101201672885282055697357796688733894760832915082463 : Int) * 6414564216839872713637732205481351056536298300996097840908878306209806654774610215635495283613645872651220814212425157856440282925927734375 * 24312483556341316870556949843043364220448796462028449432511468324912005906867061306323083510367398690448816743957181393351331627633607150033337686425600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) = N3.frac (109822858223911092483783627267757313664249480974305027238405176043814225540533906305653820247977270478931402101201672885282055697357796688733894760832915082463) (1326135466709526374757651809620547139297207079747006332682443726813382140374566980344895464201858110388117276943118985091890816052742208183636601077760000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1326135466709526374757651809620547139297207079747006332682443726813382140374566980344895464201858110388117276943118985091890816052742208183636601077760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1194443413779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14587490133804790122334169905826018532269277877217069659506880994947203544120236783793850106220439214269290046374308836010798976580164290020002611855360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((109822858223911092483783627267757313664249480974305027238405176043814225540533906305653820247977270478931402101201672885282055697357796688733894760832915082463 : Int) * 1194443413779 + (1 : Int) * 1326135466709526374757651809620547139297207079747006332682443726813382140374566980344895464201858110388117276943118985091890816052742208183636601077760000000000) * (14587490133804790122334169905826018532269277877217069659506880994947203544120236783793850106220439214269290046374308836010798976580164290020002611855360000000000 : Int) = (1208051440475234810297431659387949444681847284327370750270695417415777917949770871152608419196302878793041978183217999656974154940648851732617993509002065907093 : Int) * 1326135466709526374757651809620547139297207079747006332682443726813382140374566980344895464201858110388117276943118985091890816052742208183636601077760000000000 * 1194443413779 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) + ((q11EdgeS002G011082F03LogUp - q11EdgeS002G011082F03LogDown) / q11EdgeS002G011082F03LogDown)) = N3.frac (1208051440475234810297431659387949444681847284327370750270695417415777917949770871152608419196302878793041978183217999656974154940648851732617993509002065907093) (14587490133804790122334169905826018532269277877217069659506880994947203544120236783793850106220439214269290046374308836010798976580164290020002611855360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G011082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14587490133804790122334169905826018532269277877217069659506880994947203544120236783793850106220439214269290046374308836010798976580164290020002611855360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (142455958337937403538419627986582212229192166769697945893621884716281284610549187341736817443558976701848535609124109726667958755665666894726588006400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1208051440475234810297431659387949444681847284327370750270695417415777917949770871152608419196302878793041978183217999656974154940648851732617993509002065907093 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 14587490133804790122334169905826018532269277877217069659506880994947203544120236783793850106220439214269290046374308836010798976580164290020002611855360000000000) * (142455958337937403538419627986582212229192166769697945893621884716281284610549187341736817443558976701848535609124109726667958755665666894726588006400000000000000000000 : Int) = (505512106727922684690069172187632668238207631153388439993097076121593962553648313717564979824488820368354421593405439934258423895386471955135174880786250828649233899501 : Int) * 14587490133804790122334169905826018532269277877217069659506880994947203544120236783793850106220439214269290046374308836010798976580164290020002611855360000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) + ((q11EdgeS002G011082F03LogUp - q11EdgeS002G011082F03LogDown) / q11EdgeS002G011082F03LogDown)) + ((q11EdgeS002G011082F03LogK : Rat) * L2.hi)) = N3.frac (505512106727922684690069172187632668238207631153388439993097076121593962553648313717564979824488820368354421593405439934258423895386471955135174880786250828649233899501) (142455958337937403538419627986582212229192166769697945893621884716281284610549187341736817443558976701848535609124109726667958755665666894726588006400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (20350851191133914791202803998083173175598880967099706556231697816611612087221312477390973920508425243121219372732015675238279822237952413532369715200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3901672108443 : Int) * 20350851191133914791202803998083173175598880967099706556231697816611612087221312477390973920508425243121219372732015675238279822237952413532369715200000000000000000000 ≤ (72216015246829059790995858134192306176766681162207778706009807679564458484821817552165251464849787330437425672201604682354612744624068460705671050128558752406241543317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16254641860537941984908392913327015084975265114915634609955076976408935272318447374024718142262618712935857118718102848149474256213477826667502489438396114709084372992 rfl
  have hInt114 : (72216015246829059790995858134192306176766681162207778706009807679564458484821817552165251464849787330437425672201604682354612744624068460705671050128558752406241543317 : Int) * 1099511627776 < ((3901672108443 : Int)+1) * 20350851191133914791202803998083173175598880967099706556231697816611612087221312477390973920508425243121219372732015675238279822237952413532369715200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4096209330595972806294411084756158090623615852184071946276620840202676814902865103366255778245806530185362254013912827088805566024474586864867225761603885290915627007 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) + ((q11EdgeS002G011082F03LogK : Rat) * L2.lo))) = N3.frac (3901672108443) 1099511627776 := root129_rdn_cert (3901672108443 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (142455958337937403538419627986582212229192166769697945893621884716281284610549187341736817443558976701848535609124109726667958755665666894726588006400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3901672108445 : Int)-1) * 142455958337937403538419627986582212229192166769697945893621884716281284610549187341736817443558976701848535609124109726667958755665666894726588006400000000000000000000 < (505512106727922684690069172187632668238207631153388439993097076121593962553648313717564979824488820368354421593405439934258423895386471955135174880786250828649233899501 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102461056817373488018491420927763958950874871047933697365660209677549962632336813923231074758984922267099847926890911740901332111192563450906829286748020175704504139775 rfl
  have hInt118 : (505512106727922684690069172187632668238207631153388439993097076121593962553648313717564979824488820368354421593405439934258423895386471955135174880786250828649233899501 : Int) * 1099511627776 ≤ (3901672108445 : Int) * 142455958337937403538419627986582212229192166769697945893621884716281284610549187341736817443558976701848535609124109726667958755665666894726588006400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39994901520563915519928207058818253278317295721764248527961675038731321978212373418505742684574054434748687682233197985766626644473103443819758719651979824295495860224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) + ((q11EdgeS002G011082F03LogUp - q11EdgeS002G011082F03LogDown) / q11EdgeS002G011082F03LogDown)) + ((q11EdgeS002G011082F03LogK : Rat) * L2.hi))) = N3.frac (3901672108445) 1099511627776 := root129_rup_cert (3901672108445 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G011082F03LogPositive.lo = N3.frac (3901672108443) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G011082F03LogPositive.hi = N3.frac (3901672108445) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3901672108443 : Int) * 1099511627776 = (3901672108443 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) + ((q11EdgeS002G011082F03LogK : Rat) * L2.lo))) = q11EdgeS002G011082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3901672108445 : Int) * 1099511627776 = (3901672108445 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F03LogY * q11EdgeS002G011082F03LogP6) / ((1 : Rat) - (q11EdgeS002G011082F03LogY ^ 2))))) + ((q11EdgeS002G011082F03LogUp - q11EdgeS002G011082F03LogDown) / q11EdgeS002G011082F03LogDown)) + ((q11EdgeS002G011082F03LogK : Rat) * L2.hi))) = q11EdgeS002G011082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G011082F03LogValue : QI := ⟨((3901672108443 : Rat) / 1099511627776), ((3901672108445 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082F03LogValue_exact : logI q11EdgeS002G011082F03LogArgument = q11EdgeS002G011082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082F03LogArgument q11EdgeS002G011082F03LogK q11EdgeS002G011082F03LogPositive q11EdgeS002G011082F03LogValue q11EdgeS002G011082F03LogK_exact q11EdgeS002G011082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F03LogArgument = N3.frac (214277842552935061635866204178688657073721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (214277842552935061635866204178688657073721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214277842552935061635866204178688657073720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F03LogPositive.lo = N3.frac (3901672108443) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G011082F03LogPositive.hi = N3.frac (3901672108445) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G011082F03LogValue.lo = N3.frac (3901672108443) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G011082F03LogValue.hi = N3.frac (3901672108445) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3901672108443 : Int) * 1099511627776 = (3901672108443 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G011082F03LogPositive.lo = q11EdgeS002G011082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3901672108445 : Int) * 1099511627776 = (3901672108445 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G011082F03LogPositive.hi = q11EdgeS002G011082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082F03AtanMagnitude : Rat := ((154243559593673311687 : Rat) / 4192075431250000000)
def q11EdgeS002G011082F03AtanReduced : Rat := ((4192075431250000000 : Rat) / 154243559593673311687)
def q11EdgeS002G011082F03AtanRatio : Rat := ((4192075431250000000 : Rat) / 154243559593673311687)
def q11EdgeS002G011082F03AtanDown : Rat := ((14941420223 : Rat) / 549755813888)
def q11EdgeS002G011082F03AtanUp : Rat := ((29882840447 : Rat) / 1099511627776)
def q11EdgeS002G011082F03AtanIndex : Nat := 0
theorem q11EdgeS002G011082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082F03AtanArgument = q11EdgeS002G011082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082F03AtanArgument = N3.frac (154243559593673311687) (4192075431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt5 : (0 : Int) * 4192075431250000000 ≤ (154243559593673311687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154243559593673311687 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082F03AtanMagnitude = N3.frac (154243559593673311687) (4192075431250000000) := rfl
  have hInt8 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (154243559593673311687 : Int) * 4192075431250000000 = (154243559593673311687 : Int) * 4192075431250000000 := rfl
  have hBridge11 : q11EdgeS002G011082F03AtanArgument = q11EdgeS002G011082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082F03AtanMagnitude = q11EdgeS002G011082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G011082F03AtanMagnitude = N3.frac (154243559593673311687) (4192075431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt5 : (1 : Int) * 4192075431250000000 < (154243559593673311687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150051484162423311686 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4192075431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4192075431250000000 * (154243559593673311687 : Int) = (4192075431250000000 : Int) * 1 * (154243559593673311687 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082F03AtanMagnitude) = N3.frac (4192075431250000000) (154243559593673311687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082F03AtanReduced = N3.frac (4192075431250000000) (154243559593673311687) := rfl
  have hInt14 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4192075431250000000 : Int) * 154243559593673311687 = (4192075431250000000 : Int) * 154243559593673311687 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082F03AtanMagnitude) = q11EdgeS002G011082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082F03AtanIndex_exact : atIdx q11EdgeS002G011082F03AtanReduced = q11EdgeS002G011082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G011082F03AtanReduced = N3.frac (4192075431250000000) (154243559593673311687) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (154243559593673311687 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154243559593673311686 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4192075431250000000 : Int) * 8 < (1 : Int) * 154243559593673311687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120706956143673311686 rfl
  have hBridge13 : q11EdgeS002G011082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082F03AtanIndex]
theorem q11EdgeS002G011082F03AtanRatio_exact : (q11EdgeS002G011082F03AtanReduced - (q11EdgeS002G011082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082F03AtanReduced * ((q11EdgeS002G011082F03AtanIndex : Rat) / 4)) = q11EdgeS002G011082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G011082F03AtanReduced = N3.frac (4192075431250000000) (154243559593673311687) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4192075431250000000 : Int) * 1 - (0 : Int) * 154243559593673311687) * (154243559593673311687 : Int) = (4192075431250000000 : Int) * 154243559593673311687 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082F03AtanReduced - ((q11EdgeS002G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4192075431250000000) (154243559593673311687) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4192075431250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 154243559593673311687 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082F03AtanReduced * ((q11EdgeS002G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082F03AtanReduced * ((q11EdgeS002G011082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4192075431250000000 : Int) * 1 * (154243559593673311687 : Int) = (4192075431250000000 : Int) * 154243559593673311687 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F03AtanReduced - ((q11EdgeS002G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F03AtanReduced * ((q11EdgeS002G011082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4192075431250000000) (154243559593673311687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082F03AtanRatio = N3.frac (4192075431250000000) (154243559593673311687) := rfl
  have hInt35 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (154243559593673311687 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4192075431250000000 : Int) * 154243559593673311687 = (4192075431250000000 : Int) * 154243559593673311687 := rfl
  have hBridge38 : ((q11EdgeS002G011082F03AtanReduced - ((q11EdgeS002G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F03AtanReduced * ((q11EdgeS002G011082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082F03AtanDown_exact : rdn q11EdgeS002G011082F03AtanRatio = q11EdgeS002G011082F03AtanDown := by
  have hBridge1 : q11EdgeS002G011082F03AtanRatio = N3.frac (4192075431250000000) (154243559593673311687) := rfl
  have hInt2 : 0 < (154243559593673311687 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29882840446 : Int) * 154243559593673311687 ≤ (4192075431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12632514208951907598 rfl
  have hInt4 : (4192075431250000000 : Int) * 1099511627776 < ((29882840446 : Int)+1) * 154243559593673311687 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141611045384721404088 rfl
  have hBridge5 : (rdn q11EdgeS002G011082F03AtanRatio) = N3.frac (29882840446) 1099511627776 := root129_rdn_cert (29882840446 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29882840446 : Int) * 549755813888 = (14941420223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082F03AtanRatio) = q11EdgeS002G011082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082F03AtanUp_exact : rup q11EdgeS002G011082F03AtanRatio = q11EdgeS002G011082F03AtanUp := by
  have hBridge1 : q11EdgeS002G011082F03AtanRatio = N3.frac (4192075431250000000) (154243559593673311687) := rfl
  have hInt2 : 0 < (154243559593673311687 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29882840447 : Int)-1) * 154243559593673311687 < (4192075431250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12632514208951907597 rfl
  have hInt4 : (4192075431250000000 : Int) * 1099511627776 ≤ (29882840447 : Int) * 154243559593673311687 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141611045384721404089 rfl
  have hBridge5 : (rup q11EdgeS002G011082F03AtanRatio) = N3.frac (29882840447) 1099511627776 := root129_rup_cert (29882840447 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F03AtanUp = N3.frac (29882840447) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29882840447 : Int) * 1099511627776 = (29882840447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082F03AtanRatio) = q11EdgeS002G011082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082F03AtanH0 : Rat := ((8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G011082F03AtanH1 : Rat := ((9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G011082F03AtanH2 : Rat := ((19121552553184781382799479265055829938700769156016105592901539674411527237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G011082F03AtanH3 : Rat := ((9037849178757737906640432946852165641422281100095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G011082F03AtanH4 : Rat := ((3322536789595707770114423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G011082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F03AtanP1 : Rat := ((223246038280273369729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G011082F03AtanP2 : Rat := ((49838793607837282776369929183248733533441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G011082F03AtanP3 : Rat := ((11126313225617885756206927300153108516312663043747109978607489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G011082F03AtanP4 : Rat := ((2483905348284602397414094716937885161477696335246720613699114932988064045065300481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G011082F03AtanP5 : Rat := ((554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G011082F03AtanP6 : Rat := ((123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G011082F03AtanH6_exact : hsum (-q11EdgeS002G011082F03AtanDown ^ 2) 6 0 = q11EdgeS002G011082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge8 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (-223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082F03AtanH5_exact : hsum (-q11EdgeS002G011082F03AtanDown ^ 2) 5 1 = q11EdgeS002G011082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge8 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (-223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-223246038280273369729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH6)) = q11EdgeS002G011082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F03AtanDown ^ 2) 5 0 q11EdgeS002G011082F03AtanH6 q11EdgeS002G011082F03AtanH5 q11EdgeS002G011082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c4bca5819de9b594 : q11EdgeS002G011082F03AtanH4 = N3.frac (3322536789595707770114423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanH4_exact : hsum (-q11EdgeS002G011082F03AtanDown ^ 2) 4 2 = q11EdgeS002G011082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge8 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (-223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F03AtanH4 = N3.frac (3322536789595707770114423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4bca5819de9b594
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-223246038280273369729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-223246038280273369729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH5) = N3.frac (-223246038280273369729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-223246038280273369729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322536789595707770114423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH5)) = N3.frac (3322536789595707770114423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322536789595707770114423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322536789595707770114423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH5)) = q11EdgeS002G011082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F03AtanDown ^ 2) 4 1 q11EdgeS002G011082F03AtanH5 q11EdgeS002G011082F03AtanH4 q11EdgeS002G011082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f19c12c9f567aafd : q11EdgeS002G011082F03AtanH3 = N3.frac (9037849178757737906640432946852165641422281100095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanH3_exact : hsum (-q11EdgeS002G011082F03AtanDown ^ 2) 3 3 = q11EdgeS002G011082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge8 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (-223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F03AtanH3 = N3.frac (9037849178757737906640432946852165641422281100095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f19c12c9f567aafd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F03AtanH4 = N3.frac (3322536789595707770114423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c4bca5819de9b594
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-223246038280273369729 : Int) * (3322536789595707770114423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-741743175317699963552422225690791814114501367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH4) = N3.frac (-741743175317699963552422225690791814114501367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-741743175317699963552422225690791814114501367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037849178757737906640432946852165641422281100095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH4)) = N3.frac (9037849178757737906640432946852165641422281100095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037849178757737906640432946852165641422281100095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037849178757737906640432946852165641422281100095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH4)) = q11EdgeS002G011082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F03AtanDown ^ 2) 3 2 q11EdgeS002G011082F03AtanH4 q11EdgeS002G011082F03AtanH3 q11EdgeS002G011082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba0527d2c4cfa52d : q11EdgeS002G011082F03AtanH2 = N3.frac (19121552553184781382799479265055829938700769156016105592901539674411527237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanH2_exact : hsum (-q11EdgeS002G011082F03AtanDown ^ 2) 2 4 = q11EdgeS002G011082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge8 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (-223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F03AtanH2 = N3.frac (19121552553184781382799479265055829938700769156016105592901539674411527237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba0527d2c4cfa52d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F03AtanH3 = N3.frac (9037849178757737906640432946852165641422281100095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f19c12c9f567aafd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-223246038280273369729 : Int) * (9037849178757737906640432946852165641422281100095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2017664023732287193932797035216923098740982968041187601795494792024255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH3) = N3.frac (-2017664023732287193932797035216923098740982968041187601795494792024255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2017664023732287193932797035216923098740982968041187601795494792024255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121552553184781382799479265055829938700769156016105592901539674411527237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH3)) = N3.frac (19121552553184781382799479265055829938700769156016105592901539674411527237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121552553184781382799479265055829938700769156016105592901539674411527237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121552553184781382799479265055829938700769156016105592901539674411527237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH3)) = q11EdgeS002G011082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F03AtanDown ^ 2) 2 3 q11EdgeS002G011082F03AtanH3 q11EdgeS002G011082F03AtanH2 q11EdgeS002G011082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_940f20646d3f5d6b : q11EdgeS002G011082F03AtanH1 = N3.frac (9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanH1_exact : hsum (-q11EdgeS002G011082F03AtanDown ^ 2) 1 5 = q11EdgeS002G011082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge8 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (-223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F03AtanH1 = N3.frac (9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_940f20646d3f5d6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F03AtanH2 = N3.frac (19121552553184781382799479265055829938700769156016105592901539674411527237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ba0527d2c4cfa52d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-223246038280273369729 : Int) * (19121552553184781382799479265055829938700769156016105592901539674411527237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4268810853266548694137407263344260215740391395869627517365690903930181424249041259795254808773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH2) = N3.frac (-4268810853266548694137407263344260215740391395869627517365690903930181424249041259795254808773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4268810853266548694137407263344260215740391395869627517365690903930181424249041259795254808773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH2)) = N3.frac (9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH2)) = q11EdgeS002G011082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F03AtanDown ^ 2) 1 4 q11EdgeS002G011082F03AtanH2 q11EdgeS002G011082F03AtanH1 q11EdgeS002G011082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7b4aaae95d1742c7 : q11EdgeS002G011082F03AtanH0 = N3.frac (8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanH0_exact : hsum (-q11EdgeS002G011082F03AtanDown ^ 2) 0 6 = q11EdgeS002G011082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge8 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (-223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F03AtanH0 = N3.frac (8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7b4aaae95d1742c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F03AtanH1 = N3.frac (9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_940f20646d3f5d6b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-223246038280273369729 : Int) * (9632703948868026987111526931118814694339430402830434861892138438137725222000125315289115723362107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2150462994511532005100812290288033193090663131063471869450254967802701623134825667510445637140453454745401098159459003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH1) = N3.frac (-2150462994511532005100812290288033193090663131063471869450254967802701623134825667510445637140453454745401098159459003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2150462994511532005100812290288033193090663131063471869450254967802701623134825667510445637140453454745401098159459003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH1)) = N3.frac (8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F03AtanDown ^ 2)) * q11EdgeS002G011082F03AtanH1)) = q11EdgeS002G011082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F03AtanDown ^ 2) 0 5 q11EdgeS002G011082F03AtanH1 q11EdgeS002G011082F03AtanH0 q11EdgeS002G011082F03AtanH1_exact hBridge33
theorem q11EdgeS002G011082F03AtanP0_exact : (q11EdgeS002G011082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d00270dbb9a022f0 : q11EdgeS002G011082F03AtanP1 = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanP1_exact : (q11EdgeS002G011082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G011082F03AtanP1 = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d00270dbb9a022f0
  have hBridge2 : q11EdgeS002G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge10 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (223246038280273369729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F03AtanP0 * (q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223246038280273369729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (223246038280273369729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F03AtanP0 * (q11EdgeS002G011082F03AtanDown ^ 2)) = q11EdgeS002G011082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03AtanDown ^ 2) 0 q11EdgeS002G011082F03AtanP0 q11EdgeS002G011082F03AtanP1 q11EdgeS002G011082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_45a701a961e820da : q11EdgeS002G011082F03AtanP2 = N3.frac (49838793607837282776369929183248733533441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanP2_exact : (q11EdgeS002G011082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G011082F03AtanP2 = N3.frac (49838793607837282776369929183248733533441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_45a701a961e820da
  have hBridge2 : q11EdgeS002G011082F03AtanP1 = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d00270dbb9a022f0
  have hBridge3 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge10 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223246038280273369729 : Int) * (223246038280273369729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (49838793607837282776369929183248733533441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F03AtanP1 * (q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (49838793607837282776369929183248733533441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49838793607837282776369929183248733533441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (49838793607837282776369929183248733533441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F03AtanP1 * (q11EdgeS002G011082F03AtanDown ^ 2)) = q11EdgeS002G011082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03AtanDown ^ 2) 1 q11EdgeS002G011082F03AtanP1 q11EdgeS002G011082F03AtanP2 q11EdgeS002G011082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_10598c6cfbe13726 : q11EdgeS002G011082F03AtanP3 = N3.frac (11126313225617885756206927300153108516312663043747109978607489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanP3_exact : (q11EdgeS002G011082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G011082F03AtanP3 = N3.frac (11126313225617885756206927300153108516312663043747109978607489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10598c6cfbe13726
  have hBridge2 : q11EdgeS002G011082F03AtanP2 = N3.frac (49838793607837282776369929183248733533441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_45a701a961e820da
  have hBridge3 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge10 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49838793607837282776369929183248733533441 : Int) * (223246038280273369729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11126313225617885756206927300153108516312663043747109978607489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F03AtanP2 * (q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (11126313225617885756206927300153108516312663043747109978607489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11126313225617885756206927300153108516312663043747109978607489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11126313225617885756206927300153108516312663043747109978607489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F03AtanP2 * (q11EdgeS002G011082F03AtanDown ^ 2)) = q11EdgeS002G011082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03AtanDown ^ 2) 2 q11EdgeS002G011082F03AtanP2 q11EdgeS002G011082F03AtanP3 q11EdgeS002G011082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5aeb5effc271e56 : q11EdgeS002G011082F03AtanP4 = N3.frac (2483905348284602397414094716937885161477696335246720613699114932988064045065300481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanP4_exact : (q11EdgeS002G011082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G011082F03AtanP4 = N3.frac (2483905348284602397414094716937885161477696335246720613699114932988064045065300481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5aeb5effc271e56
  have hBridge2 : q11EdgeS002G011082F03AtanP3 = N3.frac (11126313225617885756206927300153108516312663043747109978607489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_10598c6cfbe13726
  have hBridge3 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge10 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11126313225617885756206927300153108516312663043747109978607489 : Int) * (223246038280273369729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2483905348284602397414094716937885161477696335246720613699114932988064045065300481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F03AtanP3 * (q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (2483905348284602397414094716937885161477696335246720613699114932988064045065300481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2483905348284602397414094716937885161477696335246720613699114932988064045065300481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2483905348284602397414094716937885161477696335246720613699114932988064045065300481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F03AtanP3 * (q11EdgeS002G011082F03AtanDown ^ 2)) = q11EdgeS002G011082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03AtanDown ^ 2) 3 q11EdgeS002G011082F03AtanP3 q11EdgeS002G011082F03AtanP4 q11EdgeS002G011082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ce7ad47a834bddda : q11EdgeS002G011082F03AtanP5 = N3.frac (554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanP5_exact : (q11EdgeS002G011082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G011082F03AtanP5 = N3.frac (554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce7ad47a834bddda
  have hBridge2 : q11EdgeS002G011082F03AtanP4 = N3.frac (2483905348284602397414094716937885161477696335246720613699114932988064045065300481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5aeb5effc271e56
  have hBridge3 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge10 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2483905348284602397414094716937885161477696335246720613699114932988064045065300481 : Int) * (223246038280273369729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F03AtanP4 * (q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F03AtanP4 * (q11EdgeS002G011082F03AtanDown ^ 2)) = q11EdgeS002G011082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03AtanDown ^ 2) 4 q11EdgeS002G011082F03AtanP4 q11EdgeS002G011082F03AtanP5 q11EdgeS002G011082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_628099783f888367 : q11EdgeS002G011082F03AtanP6 = N3.frac (123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanP6_exact : (q11EdgeS002G011082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G011082F03AtanP6 = N3.frac (123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_628099783f888367
  have hBridge2 : q11EdgeS002G011082F03AtanP5 = N3.frac (554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce7ad47a834bddda
  have hBridge3 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14941420223 : Int) * (14941420223 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (223246038280273369729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F03AtanDown ^ 2) = (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanDown) := pow_two q11EdgeS002G011082F03AtanDown
  have hBridge10 : (q11EdgeS002G011082F03AtanDown ^ 2) = N3.frac (223246038280273369729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (554522028467720103679608974561314716515043418801131382457048393894278621324510516509262557659794539649 : Int) * (223246038280273369729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F03AtanP5 * (q11EdgeS002G011082F03AtanDown ^ 2)) = N3.frac (123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F03AtanP5 * (q11EdgeS002G011082F03AtanDown ^ 2)) = q11EdgeS002G011082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F03AtanDown ^ 2) 5 q11EdgeS002G011082F03AtanP5 q11EdgeS002G011082F03AtanP6 q11EdgeS002G011082F03AtanP5_exact hBridge19
def q11EdgeS002G011082F03AtanSeries : QI := ⟨((512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Rat) / (45045 * 2 ^ 507)), ((512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G011082F03AtanShifted : QI := ⟨((512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Rat) / (45045 * 2 ^ 507)), ((512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G011082F03AtanPositive : QI := ⟨((555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221 : Rat) / (859165191650390625 * 2 ^ 507)), ((555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G011082F03AtanValue : QI := ⟨((1697233340217 : Rat) / 1099511627776), ((1697233340219 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_41f751c54fb4f6bb : q11EdgeS002G011082F03AtanSeries.lo = N3.frac (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_139241541a7c3924 : q11EdgeS002G011082F03AtanSeries.hi = N3.frac (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanSeries_exact : atser q11EdgeS002G011082F03AtanRatio = q11EdgeS002G011082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082F03AtanRatio q11EdgeS002G011082F03AtanDown q11EdgeS002G011082F03AtanUp q11EdgeS002G011082F03AtanH0 q11EdgeS002G011082F03AtanP6 q11EdgeS002G011082F03AtanSeries
    q11EdgeS002G011082F03AtanDown_exact q11EdgeS002G011082F03AtanUp_exact q11EdgeS002G011082F03AtanH0_exact q11EdgeS002G011082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F03AtanDown = N3.frac (14941420223) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G011082F03AtanUp = N3.frac (29882840447) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082F03AtanH0 = N3.frac (8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7b4aaae95d1742c7
  have hBridge7 : q11EdgeS002G011082F03AtanP6 = N3.frac (123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_628099783f888367
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14941420223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14941420223 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14941420223 : Int) * (8735638431117928178109899120317559764221392317487353981214763290357728558424086599519717239046138439050532422032280057157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (130522844715521404578272792632802697643148623021722387321681826332708986387182284528367205242725698103287278049470280004805195686011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanH0) = N3.frac (130522844715521404578272792632802697643148623021722387321681826332708986387182284528367205242725698103287278049470280004805195686011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14941420223 : Int) * (123794845994559481547030304920337558018446525767476877559136444990050322042776063272251375982844986146792936671219526885121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1849670815446281585563193923530587993363252727146269614046976157590664915557596942836344263849656577087846830572917741073839107201983 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanP6) = N3.frac (1849670815446281585563193923530587993363252727146269614046976157590664915557596942836344263849656577087846830572917741073839107201983) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1849670815446281585563193923530587993363252727146269614046976157590664915557596942836344263849656577087846830572917741073839107201983 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1849670815446281585563193923530587993363252727146269614046976157590664915557596942836344263849656577087846830572917741073839107201983 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanP6) / (13 : Rat)) = N3.frac (1849670815446281585563193923530587993363252727146269614046976157590664915557596942836344263849656577087846830572917741073839107201983) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((130522844715521404578272792632802697643148623021722387321681826332708986387182284528367205242725698103287278049470280004805195686011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1849670815446281585563193923530587993363252727146269614046976157590664915557596942836344263849656577087846830572917741073839107201983 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanH0) - ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanP6) / (13 : Rat))) = N3.frac (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((130522844715521404578272792632802697643148623021722387321681826332708986387182284528367205242725698103287278049470280004805195686011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1849670815446281585563193923530587993363252727146269614046976157590664915557596942836344263849656577087846830572917741073839107201983 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (512825420334970224207680842413910832029975446771959314916638675569210158093842570622769675926206656745403636106680586717390886093460821982592611505910008887 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanH0) + ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanP6) / (13 : Rat))) = N3.frac (512825420334970224207680842413910832029975446771959314916638675569210158093842570622769675926206656745403636106680586717390886093460821982592611505910008887) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29882840447 : Int) * 549755813888 - (14941420223 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G011082F03AtanUp - q11EdgeS002G011082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((512825420334970224207680842413910832029975446771959314916638675569210158093842570622769675926206656745403636106680586717390886093460821982592611505910008887 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanH0) + ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F03AtanUp - q11EdgeS002G011082F03AtanDown)) = N3.frac (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082F03AtanSeries.lo = N3.frac (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41f751c54fb4f6bb
  have hBridge52 : q11EdgeS002G011082F03AtanSeries.hi = N3.frac (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_139241541a7c3924
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanH0) - ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanP6) / (13 : Rat))) = q11EdgeS002G011082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanH0) + ((q11EdgeS002G011082F03AtanDown * q11EdgeS002G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F03AtanUp - q11EdgeS002G011082F03AtanDown)) = q11EdgeS002G011082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f49f14f5a0bd6db7 : q11EdgeS002G011082F03AtanShifted.lo = N3.frac (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce425cb35aaffe7f : q11EdgeS002G011082F03AtanShifted.hi = N3.frac (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanShifted_exact : atanS q11EdgeS002G011082F03AtanReduced = q11EdgeS002G011082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082F03AtanReduced q11EdgeS002G011082F03AtanRatio q11EdgeS002G011082F03AtanIndex q11EdgeS002G011082F03AtanSeries q11EdgeS002G011082F03AtanShifted
    q11EdgeS002G011082F03AtanIndex_exact q11EdgeS002G011082F03AtanRatio_exact q11EdgeS002G011082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F03AtanSeries.lo = N3.frac (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_41f751c54fb4f6bb
  have hBridge5 : q11EdgeS002G011082F03AtanSeries.hi = N3.frac (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_139241541a7c3924
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082F03AtanSeries.lo) = N3.frac (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082F03AtanSeries.hi) = N3.frac (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082F03AtanShifted.lo = N3.frac (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f49f14f5a0bd6db7
  have hBridge17 : q11EdgeS002G011082F03AtanShifted.hi = N3.frac (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce425cb35aaffe7f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082F03AtanSeries.lo) = q11EdgeS002G011082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082F03AtanSeries.hi) = q11EdgeS002G011082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_20be2e13225b65f4 : q11EdgeS002G011082F03AtanPositive.lo = N3.frac (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95af0c557da82d80 : q11EdgeS002G011082F03AtanPositive.hi = N3.frac (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F03AtanPositive_exact : atanP q11EdgeS002G011082F03AtanMagnitude = q11EdgeS002G011082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082F03AtanMagnitude q11EdgeS002G011082F03AtanReduced q11EdgeS002G011082F03AtanShifted q11EdgeS002G011082F03AtanPositive
    q11EdgeS002G011082F03AtanReduced_exact q11EdgeS002G011082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F03AtanMagnitude = N3.frac (154243559593673311687) (4192075431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt7 : (1 : Int) * 4192075431250000000 < (154243559593673311687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150051484162423311686 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082F03AtanShifted.lo = N3.frac (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f49f14f5a0bd6db7
  have hBridge24 : q11EdgeS002G011082F03AtanShifted.hi = N3.frac (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce425cb35aaffe7f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (512825420352135649433386881239909861231151371606242225480157184540212443890513086977156436467993667049663279153664766906888415552484925261947291780766190647 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F03AtanShifted.hi) = N3.frac (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (512825420334970224194862623662868100642022512881892340122631334170086509668497025850666368061392509931547770358202466638172107557590502036950906493000266697 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F03AtanShifted.lo) = N3.frac (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082F03AtanPositive.lo = N3.frac (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20be2e13225b65f4
  have hBridge46 : q11EdgeS002G011082F03AtanPositive.hi = N3.frac (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95af0c557da82d80
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F03AtanShifted.hi) = q11EdgeS002G011082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F03AtanShifted.lo) = q11EdgeS002G011082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082F03AtanValue_exact : atanI q11EdgeS002G011082F03AtanArgument = q11EdgeS002G011082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082F03AtanArgument q11EdgeS002G011082F03AtanMagnitude q11EdgeS002G011082F03AtanPositive q11EdgeS002G011082F03AtanValue
    q11EdgeS002G011082F03AtanMagnitude_exact q11EdgeS002G011082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F03AtanArgument = N3.frac (154243559593673311687) (4192075431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4192075431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192075431249999999 rfl
  have hInt7 : (0 : Int) * 4192075431250000000 ≤ (154243559593673311687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154243559593673311687 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F03AtanPositive.lo = N3.frac (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20be2e13225b65f4
  have hBridge10 : q11EdgeS002G011082F03AtanPositive.hi = N3.frac (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_95af0c557da82d80
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697233340217 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 148667359744048377451805260474821179771318040705422098706310499568194333548060537406267556903328347487894185272811471317650850980131578287302292257598545742201263275114496 rfl
  have hInt13 : (555681838838144310396805056809001925728578999142200923321079334136976957578008747641789611369855158669534360086890930060161685566634600770171080328976839787610258050101221 : Int) * 1099511627776 < ((1697233340217 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211317698685350329908409900398223751409342703835617582549243357062397333588288499031029565432658841864795489254839757682862311424920686190449620645876654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G011082F03AtanPositive.lo) = N3.frac (1697233340217) 1099511627776 := root129_rdn_cert (1697233340217 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697233340219 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 148667361991904696197406136144606109471112091757613902812573304856808014368802373614718201047351386836427460821844468776653216728361331476101520601466687210190240871350271 rfl
  have hInt17 : (555681838838471714902208426345095791224859003678948920143378318294293017461604633325212842311558807025513026881345644378139357953457702328858422166540849354284601110712347 : Int) * 1099511627776 ≤ (1697233340219 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211317696437494011162809024728438821709548652783425778442980551773783652767546662822578921288635802516262213705806760223859945676690933001650392302008512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G011082F03AtanPositive.hi) = N3.frac (1697233340219) 1099511627776 := root129_rup_cert (1697233340219 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082F03AtanValue.lo = N3.frac (1697233340217) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G011082F03AtanValue.hi = N3.frac (1697233340219) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697233340217 : Int) * 1099511627776 = (1697233340217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082F03AtanPositive.lo) = q11EdgeS002G011082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697233340219 : Int) * 1099511627776 = (1697233340219 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082F03AtanPositive.hi) = q11EdgeS002G011082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082F03 : EV := ⟨⟨((20661837691 : Rat) / 4294967296), ((661178806113 : Rat) / 137438953472)⟩, ⟨((3901672108443 : Rat) / 2199023255552), ((3901672108445 : Rat) / 2199023255552)⟩, ⟨((1697233340217 : Rat) / 1099511627776), ((1697233340219 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G011082F03AtU_exact : edge q11EdgeS002G011082F03U q11EdgeS002G011082Y = q11EdgeS002G011082F03 := by
  refine q11Edge082_exact q11EdgeS002G011082F03U q11EdgeS002G011082Y q11EdgeS002G011082F03LogArgument q11EdgeS002G011082F03AtanArgument q11EdgeS002G011082F03LogValue q11EdgeS002G011082F03AtanValue q11EdgeS002G011082F03
    q11EdgeS002G011082F03LogArgument_exact q11EdgeS002G011082F03AtanArgument_exact q11EdgeS002G011082F03LogValue_exact q11EdgeS002G011082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F03U = N3.frac (462730678781019935061) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (462730678781019935061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 462730678781019935061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082F03LogValue.lo = N3.frac (3901672108443) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G011082F03LogValue.hi = N3.frac (3901672108445) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3901672108443 : Int) * (2199023255552 : Int) = (3901672108443 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.lo) = N3.frac (3901672108443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3901672108445 : Int) * (2199023255552 : Int) = (3901672108445 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.hi) = N3.frac (3901672108445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082F03AtanValue.lo = N3.frac (1697233340217) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G011082F03AtanValue.hi = N3.frac (1697233340219) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3901672108443 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702648852891 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.lo) - (1 : Rat)) = N3.frac (1702648852891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (462730678781019935061 : Int) * (1702648852891 : Int) * (172647617212574250553720176640000 : Int) = (787867859423977386614614962111351 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.lo) - (1 : Rat))) = N3.frac (787867859423977386614614962111351) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (1697233340217 : Int) * (1079047607578589065960751104 : Int) = (266809881998327184134296875 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082F03AtanValue.lo) = N3.frac (266809881998327184134296875) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13280585939428788504132321280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((787867859423977386614614962111351 : Int) * 1079047607578589065960751104 + (266809881998327184134296875 : Int) * 172647617212574250553720176640000) * (13280585939428788504132321280000 : Int) = (63889033887977672005854035547027 : Int) * 172647617212574250553720176640000 * 1079047607578589065960751104 := rfl
  have hBridge57 : ((q11EdgeS002G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F03AtanValue.lo)) = N3.frac (63889033887977672005854035547027) (13280585939428788504132321280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3901672108445 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702648852893 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.hi) - (1 : Rat)) = N3.frac (1702648852893) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (462730678781019935061 : Int) * (1702648852893 : Int) * (172647617212574250553720176640000 : Int) = (787867859424902847972177001981473 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.hi) - (1 : Rat))) = N3.frac (787867859424902847972177001981473) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (1697233340219 : Int) * (1079047607578589065960751104 : Int) = (266809881998641589791640625 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082F03AtanValue.hi) = N3.frac (266809881998641589791640625) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13280585939428788504132321280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((787867859424902847972177001981473 : Int) * 1079047607578589065960751104 + (266809881998641589791640625 : Int) * 172647617212574250553720176640000) * (13280585939428788504132321280000 : Int) = (63889033888052730949141500152421 : Int) * 172647617212574250553720176640000 * 1079047607578589065960751104 := rfl
  have hBridge77 : ((q11EdgeS002G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F03AtanValue.hi)) = N3.frac (63889033888052730949141500152421) (13280585939428788504132321280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13280585939428788504132321280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5289430448896 : Int) * 13280585939428788504132321280000 ≤ (63889033887977672005854035547027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11633540661529126317330060541952 rfl
  have hInt80 : (63889033887977672005854035547027 : Int) * 1099511627776 < ((5289430448896 : Int)+1) * 13280585939428788504132321280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1647045277899662186802260738047 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F03AtanValue.lo))) = N3.frac (5289430448896) 1099511627776 := root129_rdn_cert (5289430448896 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13280585939428788504132321280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5289430448904 : Int)-1) * 13280585939428788504132321280000 < (63889033888052730949141500152421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197619998674283761146261405695 rfl
  have hInt84 : (63889033888052730949141500152421 : Int) * 1099511627776 ≤ (5289430448904 : Int) * 13280585939428788504132321280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12082965940754504742986059874304 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F03AtanValue.hi))) = N3.frac (5289430448904) 1099511627776 := root129_rup_cert (5289430448904 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082F03.g.lo = N3.frac (20661837691) (4294967296) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5289430448896 : Int) * 4294967296 = (20661837691 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F03AtanValue.lo))) = q11EdgeS002G011082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082F03.g.hi = N3.frac (661178806113) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5289430448904 : Int) * 137438953472 = (661178806113 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F03AtanValue.hi))) = q11EdgeS002G011082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082F03.l.lo = N3.frac (3901672108443) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3901672108443 : Int) * 2199023255552 = (3901672108443 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.lo) = q11EdgeS002G011082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082F03.l.hi = N3.frac (3901672108445) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3901672108445 : Int) * 2199023255552 = (3901672108445 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F03LogValue.hi) = q11EdgeS002G011082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082F03.a.lo = N3.frac (1697233340217) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697233340217 : Int) * 1099511627776 = (1697233340217 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G011082F03AtanValue.lo = q11EdgeS002G011082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082F03.a.hi = N3.frac (1697233340219) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697233340219 : Int) * 1099511627776 = (1697233340219 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G011082F03AtanValue.hi = q11EdgeS002G011082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082F03_exact : edge (q11EdgeS002G011082X + frequencyEdge 3) q11EdgeS002G011082Y = q11EdgeS002G011082F03 := by
  rw [q11EdgeS002G011082F03U_exact]
  exact q11EdgeS002G011082F03AtU_exact

end Li2Lean.P0.Q11Data
end
