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
def q11EdgeS002G011082F00U : Rat := ((227197539088184600061 : Rat) / 78511046564278445000)
def q11EdgeS002G011082F00LogArgument : Rat := ((51776883235518778092182485945918521203721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082F00AtanArgument : Rat := ((10818930432770695241 : Rat) / 598867918750000000)
theorem q11EdgeS002G011082F00U_exact : q11EdgeS002G011082X + frequencyEdge 0 = q11EdgeS002G011082F00U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 2 + (1 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (227197539088184600061 : Int) * 78511046564278445000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G011082X + frequencyEdge 0) = N3.frac (227197539088184600061) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082F00U = N3.frac (227197539088184600061) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (227197539088184600061 : Int) * 78511046564278445000 = (227197539088184600061 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X + frequencyEdge 0) = q11EdgeS002G011082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082F00LogArgument_exact : q11EdgeS002G011082F00U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082F00LogArgument := by
  have hBridge1 : q11EdgeS002G011082F00U = N3.frac (227197539088184600061) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (227197539088184600061 : Int) * (227197539088184600061 : Int) * (6163984432618298222817103491618025000000 : Int) = (51618721767727169230893423445918521203721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082F00U * q11EdgeS002G011082F00U) = N3.frac (51618721767727169230893423445918521203721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00U ^ 2) = (q11EdgeS002G011082F00U * q11EdgeS002G011082F00U) := pow_two q11EdgeS002G011082F00U
  have hBridge8 : (q11EdgeS002G011082F00U ^ 2) = N3.frac (51618721767727169230893423445918521203721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((51618721767727169230893423445918521203721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (51776883235518778092182485945918521203721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082F00U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (51776883235518778092182485945918521203721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082F00LogArgument = N3.frac (51776883235518778092182485945918521203721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51776883235518778092182485945918521203721 : Int) * 6163984432618298222817103491618025000000 = (51776883235518778092182485945918521203721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082F00U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082F00AtanArgument_exact : q11EdgeS002G011082F00U / q11EdgeS002G011082Y = q11EdgeS002G011082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G011082F00U = N3.frac (227197539088184600061) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (598867918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (227197539088184600061 : Int) * 15702209312855689 * (598867918750000000 : Int) = (10818930432770695241 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082F00U / q11EdgeS002G011082Y) = N3.frac (10818930432770695241) (598867918750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082F00AtanArgument = N3.frac (10818930432770695241) (598867918750000000) := rfl
  have hInt10 : (598867918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (598867918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10818930432770695241 : Int) * 598867918750000000 = (10818930432770695241 : Int) * 598867918750000000 := rfl
  have hBridge13 : (q11EdgeS002G011082F00U / q11EdgeS002G011082Y) = q11EdgeS002G011082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082F00LogK : Int := 3
def q11EdgeS002G011082F00LogDown : Rat := ((288618535775 : Rat) / 274877906944)
def q11EdgeS002G011082F00LogUp : Rat := ((1154474143101 : Rat) / 1099511627776)
def q11EdgeS002G011082F00LogY : Rat := ((13740628831 : Rat) / 563496442719)
theorem q11EdgeS002G011082F00LogK_exact : logRed q11EdgeS002G011082F00LogArgument = q11EdgeS002G011082F00LogK := by
  have hBridge1 : q11EdgeS002G011082F00LogArgument = N3.frac (51776883235518778092182485945918521203721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1025673428088990786250039357806252146681 : Int) * 51776883235518778092182485945918521203721 + (-8615559287092462442011039057421622206495 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082F00LogArgument.num = (51776883235518778092182485945918521203721 : Int) ∧ q11EdgeS002G011082F00LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (1025673428088990786250039357806252146681) (-8615559287092462442011039057421622206495) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 51776883235518778092182485945918521203721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (51776883235518778092182485945918521203721 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 51776883235518778092182485945918521203721 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6163984432618298222817103491618025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6163984432618298222817103491618025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6163984432618298222817103491618025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49311875460946385782536827932944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51776883235518778092182485945918521203721 : Int) * 1 * (49311875460946385782536827932944200000000 : Int) = (51776883235518778092182485945918521203721 : Int) * 6163984432618298222817103491618025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082F00LogArgument / pow2z (3 : Int)) = N3.frac (51776883235518778092182485945918521203721) (49311875460946385782536827932944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (49311875460946385782536827932944200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49311875460946385782536827932944199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (51776883235518778092182485945918521203721 : Int) * 3 ≤ (4 : Int) * 49311875460946385782536827932944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41916852137229208853599853894021236388837 rfl
  have hBridge42 : (q11EdgeS002G011082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (49311875460946385782536827932944200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49311875460946385782536827932944199999999 rfl
  have hInt45 : (2 : Int) * 49311875460946385782536827932944200000000 ≤ (51776883235518778092182485945918521203721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56706898784663562711473801971867163611163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G011082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 132 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G011082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 51776883235518778092182485945918521203721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G011082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G011082F00LogDown_exact : rdn (q11EdgeS002G011082F00LogArgument / pow2z q11EdgeS002G011082F00LogK) = q11EdgeS002G011082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogArgument = N3.frac (51776883235518778092182485945918521203721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49311875460946385782536827932944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51776883235518778092182485945918521203721 : Int) * 1 * (49311875460946385782536827932944200000000 : Int) = (51776883235518778092182485945918521203721 : Int) * 6163984432618298222817103491618025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F00LogArgument / pow2z q11EdgeS002G011082F00LogK) = N3.frac (51776883235518778092182485945918521203721) (49311875460946385782536827932944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49311875460946385782536827932944200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1154474143100 : Int) * 49311875460946385782536827932944200000000 ≤ (51776883235518778092182485945918521203721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23141038613865530757216797055027618154496 rfl
  have hInt18 : (51776883235518778092182485945918521203721 : Int) * 1099511627776 < ((1154474143100 : Int)+1) * 49311875460946385782536827932944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26170836847080855025320030877916581845503 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082F00LogArgument / pow2z q11EdgeS002G011082F00LogK)) = N3.frac (1154474143100) 1099511627776 := root129_rdn_cert (1154474143100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F00LogDown = N3.frac (288618535775) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154474143100 : Int) * 274877906944 = (288618535775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082F00LogArgument / pow2z q11EdgeS002G011082F00LogK)) = q11EdgeS002G011082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F00LogUp_exact : rup (q11EdgeS002G011082F00LogArgument / pow2z q11EdgeS002G011082F00LogK) = q11EdgeS002G011082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogArgument = N3.frac (51776883235518778092182485945918521203721) (6163984432618298222817103491618025000000) := rfl
  have hInt10 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49311875460946385782536827932944200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51776883235518778092182485945918521203721 : Int) * 1 * (49311875460946385782536827932944200000000 : Int) = (51776883235518778092182485945918521203721 : Int) * 6163984432618298222817103491618025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F00LogArgument / pow2z q11EdgeS002G011082F00LogK) = N3.frac (51776883235518778092182485945918521203721) (49311875460946385782536827932944200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49311875460946385782536827932944200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1154474143101 : Int)-1) * 49311875460946385782536827932944200000000 < (51776883235518778092182485945918521203721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23141038613865530757216797055027618154495 rfl
  have hInt18 : (51776883235518778092182485945918521203721 : Int) * 1099511627776 ≤ (1154474143101 : Int) * 49311875460946385782536827932944200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26170836847080855025320030877916581845504 rfl
  have hBridge19 : (rup (q11EdgeS002G011082F00LogArgument / pow2z q11EdgeS002G011082F00LogK)) = N3.frac (1154474143101) 1099511627776 := root129_rup_cert (1154474143101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082F00LogUp = N3.frac (1154474143101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154474143101 : Int) * 1099511627776 = (1154474143101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082F00LogArgument / pow2z q11EdgeS002G011082F00LogK)) = q11EdgeS002G011082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082F00LogY_exact : logCoordinate q11EdgeS002G011082F00LogDown = q11EdgeS002G011082F00LogY := by
  have hBridge1 : q11EdgeS002G011082F00LogDown = N3.frac (288618535775) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((288618535775 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (13740628831 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082F00LogDown - (1 : Rat)) = N3.frac (13740628831) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((288618535775 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (563496442719 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082F00LogDown + (1 : Rat)) = N3.frac (563496442719) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13740628831 : Int) * 274877906944 * (563496442719 : Int) = (13740628831 : Int) * 274877906944 * (563496442719 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082F00LogDown - (1 : Rat)) / (q11EdgeS002G011082F00LogDown + (1 : Rat))) = N3.frac (13740628831) (563496442719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082F00LogDown = ((q11EdgeS002G011082F00LogDown - (1 : Rat)) / (q11EdgeS002G011082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082F00LogDown = N3.frac (13740628831) (563496442719) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt23 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13740628831 : Int) * 563496442719 = (13740628831 : Int) * 563496442719 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082F00LogDown = q11EdgeS002G011082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082F00LogH0 : Rat := ((59188771056958359483518320316912165257393563078120803745797157687614940014186001384910952255101888583623024752214078172 : Rat) / 59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685)
def q11EdgeS002G011082F00LogH1 : Rat := ((62144770601594025524022324822172958615348180692780321099874305965945160664699397065108972839967 : Rat) / 186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085)
def q11EdgeS002G011082F00LogH2 : Rat := ((117436473857450047278007513426639470808250662636765893067313256040125152 : Rat) / 586932971709247342993495152001286692501879365276362214830121236386927485)
def q11EdgeS002G011082F00LogH3 : Rat := ((52837104023189139474835720338748237335781846171 : Rat) / 369688673952494794251529886326636014923192687577)
def q11EdgeS002G011082F00LogH4 : Rat := ((129426292387136352040060 : Rat) / 1164270216842213243080857)
def q11EdgeS002G011082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F00LogP1 : Rat := ((188804880671308426561 : Rat) / 317528240956967248112961)
def q11EdgeS002G011082F00LogP2 : Rat := ((35647282965307014290331838931805530286721 : Rat) / 100824183805225852977689968998173458615416187521)
def q11EdgeS002G011082F00LogP3 : Rat := ((6730381006521156434859378123238280156992777514096905701996481 : Rat) / 32014525729595309617827008290979274136466147196892484445279340166559681)
def q11EdgeS002G011082F00LogP4 : Rat := ((1270728782808667641788609710076218115653437521690294123866296119313326816468931841 : Rat) / 10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441)
def q11EdgeS002G011082F00LogP5 : Rat := ((239919796203787496840842822599681108422765763474986846278111832289405637779328448890309936122063028801 : Rat) / 3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801)
def q11EdgeS002G011082F00LogP6 : Rat := ((45298028492940734776936073632825033194529255716646603583370654577112189860447187360844779808112445202935898781669336383361 : Rat) / 1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761)
theorem q11EdgeS002G011082F00LogH6_exact : hsum (q11EdgeS002G011082F00LogY ^ 2) 6 0 = q11EdgeS002G011082F00LogH6 := by
  have hBridge1 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt2 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge6 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge8 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082F00LogH5_exact : hsum (q11EdgeS002G011082F00LogY ^ 2) 5 1 = q11EdgeS002G011082F00LogH5 := by
  have hBridge1 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt2 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge6 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge8 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188804880671308426561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317528240956967248112961 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH6)) = q11EdgeS002G011082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 5 0 q11EdgeS002G011082F00LogH6 q11EdgeS002G011082F00LogH5 q11EdgeS002G011082F00LogH6_exact hBridge32
theorem q11EdgeS002G011082F00LogH4_exact : hsum (q11EdgeS002G011082F00LogY ^ 2) 4 2 = q11EdgeS002G011082F00LogH4 := by
  have hBridge1 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt2 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge6 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge8 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogH4 = N3.frac (129426292387136352040060) (1164270216842213243080857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3492810650526639729242571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188804880671308426561 : Int) * (1 : Int) * (3492810650526639729242571 : Int) = (188804880671308426561 : Int) * 317528240956967248112961 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH5) = N3.frac (188804880671308426561) (3492810650526639729242571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3492810650526639729242571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1164270216842213243080857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3492810650526639729242571 + (188804880671308426561 : Int) * 9) * (1164270216842213243080857 : Int) = (129426292387136352040060 : Int) * 9 * 3492810650526639729242571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH5)) = N3.frac (129426292387136352040060) (1164270216842213243080857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1164270216842213243080857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1164270216842213243080857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129426292387136352040060 : Int) * 1164270216842213243080857 = (129426292387136352040060 : Int) * 1164270216842213243080857 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH5)) = q11EdgeS002G011082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 4 1 q11EdgeS002G011082F00LogH5 q11EdgeS002G011082F00LogH4 q11EdgeS002G011082F00LogH5_exact hBridge32
theorem q11EdgeS002G011082F00LogH3_exact : hsum (q11EdgeS002G011082F00LogY ^ 2) 3 3 = q11EdgeS002G011082F00LogH3 := by
  have hBridge1 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt2 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge6 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge8 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogH3 = N3.frac (52837104023189139474835720338748237335781846171) (369688673952494794251529886326636014923192687577) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F00LogH4 = N3.frac (129426292387136352040060) (1164270216842213243080857) := rfl
  have hInt19 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1164270216842213243080857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (369688673952494794251529886326636014923192687577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188804880671308426561 : Int) * (129426292387136352040060 : Int) * (369688673952494794251529886326636014923192687577 : Int) = (24436315689883153188593720657378061040033660 : Int) * 317528240956967248112961 * 1164270216842213243080857 := rfl
  have hBridge23 : ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH4) = N3.frac (24436315689883153188593720657378061040033660) (369688673952494794251529886326636014923192687577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (369688673952494794251529886326636014923192687577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369688673952494794251529886326636014923192687577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 369688673952494794251529886326636014923192687577 + (24436315689883153188593720657378061040033660 : Int) * 7) * (369688673952494794251529886326636014923192687577 : Int) = (52837104023189139474835720338748237335781846171 : Int) * 7 * 369688673952494794251529886326636014923192687577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH4)) = N3.frac (52837104023189139474835720338748237335781846171) (369688673952494794251529886326636014923192687577) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369688673952494794251529886326636014923192687577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369688673952494794251529886326636014923192687577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52837104023189139474835720338748237335781846171 : Int) * 369688673952494794251529886326636014923192687577 = (52837104023189139474835720338748237335781846171 : Int) * 369688673952494794251529886326636014923192687577 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH4)) = q11EdgeS002G011082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 3 2 q11EdgeS002G011082F00LogH4 q11EdgeS002G011082F00LogH3 q11EdgeS002G011082F00LogH4_exact hBridge32
theorem q11EdgeS002G011082F00LogH2_exact : hsum (q11EdgeS002G011082F00LogY ^ 2) 2 4 = q11EdgeS002G011082F00LogH2 := by
  have hBridge1 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt2 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge6 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge8 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogH2 = N3.frac (117436473857450047278007513426639470808250662636765893067313256040125152) (586932971709247342993495152001286692501879365276362214830121236386927485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F00LogH3 = N3.frac (52837104023189139474835720338748237335781846171) (369688673952494794251529886326636014923192687577) := rfl
  have hInt19 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369688673952494794251529886326636014923192687577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117386594341849468598699030400257338500375873055272442966024247277385497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188804880671308426561 : Int) * (52837104023189139474835720338748237335781846171 : Int) * (117386594341849468598699030400257338500375873055272442966024247277385497 : Int) = (9975903120115735861696605276426461574957916298690020257801752547931 : Int) * 317528240956967248112961 * 369688673952494794251529886326636014923192687577 := rfl
  have hBridge23 : ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH3) = N3.frac (9975903120115735861696605276426461574957916298690020257801752547931) (117386594341849468598699030400257338500375873055272442966024247277385497) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (117386594341849468598699030400257338500375873055272442966024247277385497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (586932971709247342993495152001286692501879365276362214830121236386927485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 117386594341849468598699030400257338500375873055272442966024247277385497 + (9975903120115735861696605276426461574957916298690020257801752547931 : Int) * 5) * (586932971709247342993495152001286692501879365276362214830121236386927485 : Int) = (117436473857450047278007513426639470808250662636765893067313256040125152 : Int) * 5 * 117386594341849468598699030400257338500375873055272442966024247277385497 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH3)) = N3.frac (117436473857450047278007513426639470808250662636765893067313256040125152) (586932971709247342993495152001286692501879365276362214830121236386927485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (586932971709247342993495152001286692501879365276362214830121236386927485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (586932971709247342993495152001286692501879365276362214830121236386927485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (117436473857450047278007513426639470808250662636765893067313256040125152 : Int) * 586932971709247342993495152001286692501879365276362214830121236386927485 = (117436473857450047278007513426639470808250662636765893067313256040125152 : Int) * 586932971709247342993495152001286692501879365276362214830121236386927485 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH3)) = q11EdgeS002G011082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 2 3 q11EdgeS002G011082F00LogH3 q11EdgeS002G011082F00LogH2 q11EdgeS002G011082F00LogH3_exact hBridge32
theorem q11EdgeS002G011082F00LogH1_exact : hsum (q11EdgeS002G011082F00LogY ^ 2) 1 5 = q11EdgeS002G011082F00LogH1 := by
  have hBridge1 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt2 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge6 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge8 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogH1 = N3.frac (62144770601594025524022324822172958615348180692780321099874305965945160664699397065108972839967) (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F00LogH2 = N3.frac (117436473857450047278007513426639470808250662636765893067313256040125152) (586932971709247342993495152001286692501879365276362214830121236386927485) := rfl
  have hInt19 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (586932971709247342993495152001286692501879365276362214830121236386927485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188804880671308426561 : Int) * (117436473857450047278007513426639470808250662636765893067313256040125152 : Int) * (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 : Int) = (22172579433115087768435336657469338866788694019159511300239854373793144480335905270640962272 : Int) * 317528240956967248112961 * 586932971709247342993495152001286692501879365276362214830121236386927485 := rfl
  have hBridge23 : ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH2) = N3.frac (22172579433115087768435336657469338866788694019159511300239854373793144480335905270640962272) (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 + (22172579433115087768435336657469338866788694019159511300239854373793144480335905270640962272 : Int) * 3) * (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 : Int) = (62144770601594025524022324822172958615348180692780321099874305965945160664699397065108972839967 : Int) * 3 * 186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH2)) = N3.frac (62144770601594025524022324822172958615348180692780321099874305965945160664699397065108972839967) (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62144770601594025524022324822172958615348180692780321099874305965945160664699397065108972839967 : Int) * 186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 = (62144770601594025524022324822172958615348180692780321099874305965945160664699397065108972839967 : Int) * 186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH2)) = q11EdgeS002G011082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 1 4 q11EdgeS002G011082F00LogH2 q11EdgeS002G011082F00LogH1 q11EdgeS002G011082F00LogH2_exact hBridge32
theorem q11EdgeS002G011082F00LogH0_exact : hsum (q11EdgeS002G011082F00LogY ^ 2) 0 6 = q11EdgeS002G011082F00LogH0 := by
  have hBridge1 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt2 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge6 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge8 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082F00LogH0 = N3.frac (59188771056958359483518320316912165257393563078120803745797157687614940014186001384910952255101888583623024752214078172) (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082F00LogH1 = N3.frac (62144770601594025524022324822172958615348180692780321099874305965945160664699397065108972839967) (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085) := rfl
  have hInt19 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188804880671308426561 : Int) * (62144770601594025524022324822172958615348180692780321099874305965945160664699397065108972839967 : Int) * (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 : Int) = (11733235997779795969330346828400887174825962386990261797667512642964529418749830953981952943796914468161130425163487 : Int) * 317528240956967248112961 * 186367794066482731308761668456546467829444175996283484765722198334714102560657183479514995633085 := rfl
  have hBridge23 : ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH1) = N3.frac (11733235997779795969330346828400887174825962386990261797667512642964529418749830953981952943796914468161130425163487) (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 + (11733235997779795969330346828400887174825962386990261797667512642964529418749830953981952943796914468161130425163487 : Int) * 1) * (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 : Int) = (59188771056958359483518320316912165257393563078120803745797157687614940014186001384910952255101888583623024752214078172 : Int) * 1 * 59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH1)) = N3.frac (59188771056958359483518320316912165257393563078120803745797157687614940014186001384910952255101888583623024752214078172) (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (59188771056958359483518320316912165257393563078120803745797157687614940014186001384910952255101888583623024752214078172 : Int) * 59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 = (59188771056958359483518320316912165257393563078120803745797157687614940014186001384910952255101888583623024752214078172 : Int) * 59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082F00LogY ^ 2) * q11EdgeS002G011082F00LogH1)) = q11EdgeS002G011082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 0 5 q11EdgeS002G011082F00LogH1 q11EdgeS002G011082F00LogH0 q11EdgeS002G011082F00LogH1_exact hBridge32
theorem q11EdgeS002G011082F00LogP0_exact : (q11EdgeS002G011082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F00LogP0 := by
  have hBridge1 : q11EdgeS002G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082F00LogP1_exact : (q11EdgeS002G011082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F00LogP1 := by
  have hBridge1 : q11EdgeS002G011082F00LogP1 = N3.frac (188804880671308426561) (317528240956967248112961) := rfl
  have hBridge2 : q11EdgeS002G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt4 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge8 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge10 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (188804880671308426561 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 1 * 317528240956967248112961 := rfl
  have hBridge15 : (q11EdgeS002G011082F00LogP0 * (q11EdgeS002G011082F00LogY ^ 2)) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188804880671308426561 : Int) * 317528240956967248112961 = (188804880671308426561 : Int) * 317528240956967248112961 := rfl
  have hBridge19 : (q11EdgeS002G011082F00LogP0 * (q11EdgeS002G011082F00LogY ^ 2)) = q11EdgeS002G011082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 0 q11EdgeS002G011082F00LogP0 q11EdgeS002G011082F00LogP1 q11EdgeS002G011082F00LogP0_exact hBridge19
theorem q11EdgeS002G011082F00LogP2_exact : (q11EdgeS002G011082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F00LogP2 := by
  have hBridge1 : q11EdgeS002G011082F00LogP2 = N3.frac (35647282965307014290331838931805530286721) (100824183805225852977689968998173458615416187521) := rfl
  have hBridge2 : q11EdgeS002G011082F00LogP1 = N3.frac (188804880671308426561) (317528240956967248112961) := rfl
  have hBridge3 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt4 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge8 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge10 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge9.trans hBridge8
  have hInt11 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100824183805225852977689968998173458615416187521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188804880671308426561 : Int) * (188804880671308426561 : Int) * (100824183805225852977689968998173458615416187521 : Int) = (35647282965307014290331838931805530286721 : Int) * 317528240956967248112961 * 317528240956967248112961 := rfl
  have hBridge15 : (q11EdgeS002G011082F00LogP1 * (q11EdgeS002G011082F00LogY ^ 2)) = N3.frac (35647282965307014290331838931805530286721) (100824183805225852977689968998173458615416187521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100824183805225852977689968998173458615416187521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100824183805225852977689968998173458615416187521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35647282965307014290331838931805530286721 : Int) * 100824183805225852977689968998173458615416187521 = (35647282965307014290331838931805530286721 : Int) * 100824183805225852977689968998173458615416187521 := rfl
  have hBridge19 : (q11EdgeS002G011082F00LogP1 * (q11EdgeS002G011082F00LogY ^ 2)) = q11EdgeS002G011082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 1 q11EdgeS002G011082F00LogP1 q11EdgeS002G011082F00LogP2 q11EdgeS002G011082F00LogP1_exact hBridge19
theorem q11EdgeS002G011082F00LogP3_exact : (q11EdgeS002G011082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F00LogP3 := by
  have hBridge1 : q11EdgeS002G011082F00LogP3 = N3.frac (6730381006521156434859378123238280156992777514096905701996481) (32014525729595309617827008290979274136466147196892484445279340166559681) := rfl
  have hBridge2 : q11EdgeS002G011082F00LogP2 = N3.frac (35647282965307014290331838931805530286721) (100824183805225852977689968998173458615416187521) := rfl
  have hBridge3 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt4 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge8 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge10 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge9.trans hBridge8
  have hInt11 : (100824183805225852977689968998173458615416187521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32014525729595309617827008290979274136466147196892484445279340166559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35647282965307014290331838931805530286721 : Int) * (188804880671308426561 : Int) * (32014525729595309617827008290979274136466147196892484445279340166559681 : Int) = (6730381006521156434859378123238280156992777514096905701996481 : Int) * 100824183805225852977689968998173458615416187521 * 317528240956967248112961 := rfl
  have hBridge15 : (q11EdgeS002G011082F00LogP2 * (q11EdgeS002G011082F00LogY ^ 2)) = N3.frac (6730381006521156434859378123238280156992777514096905701996481) (32014525729595309617827008290979274136466147196892484445279340166559681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32014525729595309617827008290979274136466147196892484445279340166559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32014525729595309617827008290979274136466147196892484445279340166559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6730381006521156434859378123238280156992777514096905701996481 : Int) * 32014525729595309617827008290979274136466147196892484445279340166559681 = (6730381006521156434859378123238280156992777514096905701996481 : Int) * 32014525729595309617827008290979274136466147196892484445279340166559681 := rfl
  have hBridge19 : (q11EdgeS002G011082F00LogP2 * (q11EdgeS002G011082F00LogY ^ 2)) = q11EdgeS002G011082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 2 q11EdgeS002G011082F00LogP2 q11EdgeS002G011082F00LogP3 q11EdgeS002G011082F00LogP2_exact hBridge19
theorem q11EdgeS002G011082F00LogP4_exact : (q11EdgeS002G011082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F00LogP4 := by
  have hBridge1 : q11EdgeS002G011082F00LogP4 = N3.frac (1270728782808667641788609710076218115653437521690294123866296119313326816468931841) (10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441) := rfl
  have hBridge2 : q11EdgeS002G011082F00LogP3 = N3.frac (6730381006521156434859378123238280156992777514096905701996481) (32014525729595309617827008290979274136466147196892484445279340166559681) := rfl
  have hBridge3 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt4 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge8 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge10 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge9.trans hBridge8
  have hInt11 : (32014525729595309617827008290979274136466147196892484445279340166559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6730381006521156434859378123238280156992777514096905701996481 : Int) * (188804880671308426561 : Int) * (10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441 : Int) = (1270728782808667641788609710076218115653437521690294123866296119313326816468931841 : Int) * 32014525729595309617827008290979274136466147196892484445279340166559681 * 317528240956967248112961 := rfl
  have hBridge15 : (q11EdgeS002G011082F00LogP3 * (q11EdgeS002G011082F00LogY ^ 2)) = N3.frac (1270728782808667641788609710076218115653437521690294123866296119313326816468931841) (10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1270728782808667641788609710076218115653437521690294123866296119313326816468931841 : Int) * 10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441 = (1270728782808667641788609710076218115653437521690294123866296119313326816468931841 : Int) * 10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441 := rfl
  have hBridge19 : (q11EdgeS002G011082F00LogP3 * (q11EdgeS002G011082F00LogY ^ 2)) = q11EdgeS002G011082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 3 q11EdgeS002G011082F00LogP3 q11EdgeS002G011082F00LogP4 q11EdgeS002G011082F00LogP3_exact hBridge19
theorem q11EdgeS002G011082F00LogP5_exact : (q11EdgeS002G011082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F00LogP5 := by
  have hBridge1 : q11EdgeS002G011082F00LogP5 = N3.frac (239919796203787496840842822599681108422765763474986846278111832289405637779328448890309936122063028801) (3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801) := rfl
  have hBridge2 : q11EdgeS002G011082F00LogP4 = N3.frac (1270728782808667641788609710076218115653437521690294123866296119313326816468931841) (10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441) := rfl
  have hBridge3 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt4 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge8 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge10 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge9.trans hBridge8
  have hInt11 : (10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1270728782808667641788609710076218115653437521690294123866296119313326816468931841 : Int) * (188804880671308426561 : Int) * (3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801 : Int) = (239919796203787496840842822599681108422765763474986846278111832289405637779328448890309936122063028801 : Int) * 10165516039989967162296091006720716427060591417979099169039392636438951048763119098882636125441 * 317528240956967248112961 := rfl
  have hBridge15 : (q11EdgeS002G011082F00LogP4 * (q11EdgeS002G011082F00LogY ^ 2)) = N3.frac (239919796203787496840842822599681108422765763474986846278111832289405637779328448890309936122063028801) (3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (239919796203787496840842822599681108422765763474986846278111832289405637779328448890309936122063028801 : Int) * 3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801 = (239919796203787496840842822599681108422765763474986846278111832289405637779328448890309936122063028801 : Int) * 3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801 := rfl
  have hBridge19 : (q11EdgeS002G011082F00LogP4 * (q11EdgeS002G011082F00LogY ^ 2)) = q11EdgeS002G011082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 4 q11EdgeS002G011082F00LogP4 q11EdgeS002G011082F00LogP5 q11EdgeS002G011082F00LogP4_exact hBridge19
theorem q11EdgeS002G011082F00LogP6_exact : (q11EdgeS002G011082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F00LogP6 := by
  have hBridge1 : q11EdgeS002G011082F00LogP6 = N3.frac (45298028492940734776936073632825033194529255716646603583370654577112189860447187360844779808112445202935898781669336383361) (1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761) := rfl
  have hBridge2 : q11EdgeS002G011082F00LogP5 = N3.frac (239919796203787496840842822599681108422765763474986846278111832289405637779328448890309936122063028801) (3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801) := rfl
  have hBridge3 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hInt4 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge8 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge10 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge9.trans hBridge8
  have hInt11 : (3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (239919796203787496840842822599681108422765763474986846278111832289405637779328448890309936122063028801 : Int) * (188804880671308426561 : Int) * (1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761 : Int) = (45298028492940734776936073632825033194529255716646603583370654577112189860447187360844779808112445202935898781669336383361 : Int) * 3227838426597849801139035816550023511102840206312753462763608554998471390078213721124925652844986818317538015733940801 * 317528240956967248112961 := rfl
  have hBridge15 : (q11EdgeS002G011082F00LogP5 * (q11EdgeS002G011082F00LogY ^ 2)) = N3.frac (45298028492940734776936073632825033194529255716646603583370654577112189860447187360844779808112445202935898781669336383361) (1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45298028492940734776936073632825033194529255716646603583370654577112189860447187360844779808112445202935898781669336383361 : Int) * 1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761 = (45298028492940734776936073632825033194529255716646603583370654577112189860447187360844779808112445202935898781669336383361 : Int) * 1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761 := rfl
  have hBridge19 : (q11EdgeS002G011082F00LogP5 * (q11EdgeS002G011082F00LogY ^ 2)) = q11EdgeS002G011082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00LogY ^ 2) 5 q11EdgeS002G011082F00LogP5 q11EdgeS002G011082F00LogP6 q11EdgeS002G011082F00LogP5_exact hBridge19
def q11EdgeS002G011082F00LogPositive : QI := ⟨((2340003063241 : Rat) / 1099511627776), ((2340003063243 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082F00LogPositive_exact : logPos q11EdgeS002G011082F00LogArgument q11EdgeS002G011082F00LogK = q11EdgeS002G011082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082F00LogArgument q11EdgeS002G011082F00LogK q11EdgeS002G011082F00LogDown q11EdgeS002G011082F00LogUp q11EdgeS002G011082F00LogY q11EdgeS002G011082F00LogH0 q11EdgeS002G011082F00LogP6 q11EdgeS002G011082F00LogPositive
    q11EdgeS002G011082F00LogDown_exact q11EdgeS002G011082F00LogUp_exact q11EdgeS002G011082F00LogY_exact q11EdgeS002G011082F00LogH0_exact q11EdgeS002G011082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F00LogDown = N3.frac (288618535775) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G011082F00LogUp = N3.frac (1154474143101) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082F00LogY = N3.frac (13740628831) (563496442719) := rfl
  have hBridge7 : q11EdgeS002G011082F00LogH0 = N3.frac (59188771056958359483518320316912165257393563078120803745797157687614940014186001384910952255101888583623024752214078172) (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685) := rfl
  have hBridge8 : q11EdgeS002G011082F00LogP6 = N3.frac (45298028492940734776936073632825033194529255716646603583370654577112189860447187360844779808112445202935898781669336383361) (1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (288618535775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288618535774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (563496442719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563496442718 rfl
  have hInt15 : (0 : Int) * 563496442719 ≤ (13740628831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13740628831 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G011082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13740628831 : Int) * (59188771056958359483518320316912165257393563078120803745797157687614940014186001384910952255101888583623024752214078172 : Int) * (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 : Int) = (813290934056700377485694101463256354830378528745043821250393220000295136385259719626113358924117477114680288345699393614270976932 : Int) * 563496442719 * 59177037820960579687548989970083764370218737115733813483999490174971975484767251553956970302158091669154863621788914685 := rfl
  have hBridge21 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0) = N3.frac (813290934056700377485694101463256354830378528745043821250393220000295136385259719626113358924117477114680288345699393614270976932) (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (813290934056700377485694101463256354830378528745043821250393220000295136385259719626113358924117477114680288345699393614270976932 : Int) * (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 : Int) = (1626581868113400754971388202926512709660757057490087642500786440000590272770519439252226717848234954229360576691398787228541953864 : Int) * 1 * 33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) = N3.frac (1626581868113400754971388202926512709660757057490087642500786440000590272770519439252226717848234954229360576691398787228541953864) (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (577544328845324374999666543960909706938662119665690302807840305830020831433322053802215201494770085888958150400530916335363076599922695352751101411208159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13740628831 : Int) * (45298028492940734776936073632825033194529255716646603583370654577112189860447187360844779808112445202935898781669336383361 : Int) * (577544328845324374999666543960909706938662119665690302807840305830020831433322053802215201494770085888958150400530916335363076599922695352751101411208159 : Int) = (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991 : Int) * 563496442719 * 1024929857690920091594642221546381919562880788340415139641790001626263720515272461563713478834104323603230740061723431841977680323207334821761 := rfl
  have hBridge31 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) = N3.frac (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991) (577544328845324374999666543960909706938662119665690302807840305830020831433322053802215201494770085888958150400530916335363076599922695352751101411208159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (563496442719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13740628831 : Int) * (13740628831 : Int) * (317528240956967248112961 : Int) = (188804880671308426561 : Int) * 563496442719 * 563496442719 := rfl
  have hBridge36 : (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) = N3.frac (188804880671308426561) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G011082F00LogY ^ 2) = (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogY) := pow_two q11EdgeS002G011082F00LogY
  have hBridge38 : (q11EdgeS002G011082F00LogY ^ 2) = N3.frac (188804880671308426561) (317528240956967248112961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 317528240956967248112961 - (188804880671308426561 : Int) * 1) * (317528240956967248112961 : Int) = (317339436076295939686400 : Int) * 1 * 317528240956967248112961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2)) = N3.frac (317339436076295939686400) (317528240956967248112961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (577544328845324374999666543960909706938662119665690302807840305830020831433322053802215201494770085888958150400530916335363076599922695352751101411208159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (317528240956967248112961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (577200916279055000649406997003929692747458675696250336703344236736920779540155688479399959511460373232681864812465344220375295418383895121767570184601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (317339436076295939686400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991 : Int) * 317528240956967248112961 * (577200916279055000649406997003929692747458675696250336703344236736920779540155688479399959511460373232681864812465344220375295418383895121767570184601600 : Int) = (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991 : Int) * 577544328845324374999666543960909706938662119665690302807840305830020831433322053802215201494770085888958150400530916335363076599922695352751101411208159 * (317339436076295939686400 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))) = N3.frac (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991) (577200916279055000649406997003929692747458675696250336703344236736920779540155688479399959511460373232681864812465344220375295418383895121767570184601600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (577200916279055000649406997003929692747458675696250336703344236736920779540155688479399959511460373232681864812465344220375295418383895121767570184601600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991 : Int) * (288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800 : Int) = (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991 : Int) * 1 * 577200916279055000649406997003929692747458675696250336703344236736920779540155688479399959511460373232681864812465344220375295418383895121767570184601600 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2)))) = N3.frac (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991) (288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G011082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G011082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G011082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G011082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1154474143101 : Int) * 274877906944 - (288618535775 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G011082F00LogUp - q11EdgeS002G011082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1154474143100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (288618535775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1154474143100 : Int) = (1 : Int) * 1099511627776 * (288618535775 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G011082F00LogUp - q11EdgeS002G011082F00LogDown) / q11EdgeS002G011082F00LogDown) = N3.frac (1) (1154474143100) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1626581868113400754971388202926512709660757057490087642500786440000590272770519439252226717848234954229360576691398787228541953864 : Int) * 288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800 - (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991 : Int) * 33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515) * (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) = (154853571827710371511903260183919535262868214248170762787494730820993152529485643220453080569484924324507490949919677267743261860186279232589604950383979 : Int) * 33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 * 288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) = N3.frac (154853571827710371511903260183919535262868214248170762787494730820993152529485643220453080569484924324507490949919677267743261860186279232589604950383979) (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G011082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((154853571827710371511903260183919535262868214248170762787494730820993152529485643220453080569484924324507490949919677267743261860186279232589604950383979 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800) * (60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 : Int) = (128865416898012858897251551621298938723773560041018292988379756843312013672430916145811791713621766194382378274095222099321770050210469404549372928889583335888035028351 : Int) * 3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) + ((q11EdgeS002G011082F00LogK : Rat) * L2.lo)) = N3.frac (128865416898012858897251551621298938723773560041018292988379756843312013672430916145811791713621766194382378274095222099321770050210469404549372928889583335888035028351) (60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1626581868113400754971388202926512709660757057490087642500786440000590272770519439252226717848234954229360576691398787228541953864 : Int) * 288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800 + (622423396297560940250292167203134559091280722573125887835890728441609868718006489203282581947196512245368656644303457817847425280991 : Int) * 33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515) * (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) = (154853571827710371525596574902465875948374641926639723087502906717601922061875239246168497681281067086979707752758000537141372306360955304582248306565781 : Int) * 33346050302759009869461984344183611453074855708636618103537948538406299071182421822321377653660811224330274707995634044105280428515 * 288600458139527500324703498501964846373729337848125168351672118368460389770077844239699979755730186616340932406232672110187647709191947560883785092300800 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) = N3.frac (154853571827710371525596574902465875948374641926639723087502906717601922061875239246168497681281067086979707752758000537141372306360955304582248306565781) (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1154474143100 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((154853571827710371525596574902465875948374641926639723087502906717601922061875239246168497681281067086979707752758000537141372306360955304582248306565781 : Int) * 1154474143100 + (1 : Int) * 3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800) * (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) = (154853571830460199279218095144872540624346468211634171930546359764054473054529051492014072294598450251603165011356302925113286506621110204192759490798229 : Int) * 3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 * 1154474143100 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) + ((q11EdgeS002G011082F00LogUp - q11EdgeS002G011082F00LogDown) / q11EdgeS002G011082F00LogDown)) = N3.frac (154853571830460199279218095144872540624346468211634171930546359764054473054529051492014072294598450251603165011356302925113286506621110204192759490798229) (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G011082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((154853571830460199279218095144872540624346468211634171930546359764054473054529051492014072294598450251603165011356302925113286506621110204192759490798229 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800) * (60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 : Int) = (128865416898065307699757781977125457981742338067866671152163492063115813322254077999177121162083796505719005726819215816815004215704253529901075560168910428430858150529 : Int) * 3174605039534802503571738483521613310111022716329376851868393302053064287470856286636699777313032052779750256468559393212064124801111423169721636015308800 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) + ((q11EdgeS002G011082F00LogUp - q11EdgeS002G011082F00LogDown) / q11EdgeS002G011082F00LogDown)) + ((q11EdgeS002G011082F00LogK : Rat) * L2.hi)) = N3.frac (128865416898065307699757781977125457981742338067866671152163492063115813322254077999177121162083796505719005726819215816815004215704253529901075560168910428430858150529) (60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2340003063241 : Int) * 60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 ≤ (128865416898012858897251551621298938723773560041018292988379756843312013672430916145811791713621766194382378274095222099321770050210469404549372928889583335888035028351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10026061039892474886538259419054865126445546672327445757951339928361850404142371494153634483561467246127169452087103109501558691526411801947260596657552504314319077376 rfl
  have hInt114 : (128865416898012858897251551621298938723773560041018292988379756843312013672430916145811791713621766194382378274095222099321770050210469404549372928889583335888035028351 : Int) * 1099511627776 < ((2340003063241 : Int)+1) * 60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50524724778871305775459316026532546946900070933442223810461313080157594776194700623398164857888881660957300466517926820843292321678380662685186379342447495685680922623 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) + ((q11EdgeS002G011082F00LogK : Rat) * L2.lo))) = N3.frac (2340003063241) 1099511627776 := root129_rdn_cert (2340003063241 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2340003063243 : Int)-1) * 60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 < (128865416898065307699757781977125457981742338067866671152163492063115813322254077999177121162083796505719005726819215816815004215704253529901075560168910428430858150529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7143343439655981140980559170930240738781635074026418949395591246685885164627704857597082489698435173689517106065456747964262153720607948350078480354394556697625493503 rfl
  have hInt118 : (128865416898065307699757781977125457981742338067866671152163492063115813322254077999177121162083796505719005726819215816815004215704253529901075560168910428430858150529 : Int) * 1099511627776 ≤ (2340003063243 : Int) * 60550785818763780661997575445587412073345617605769669568412653008519445180337072117551799341450348907084469918605029930344851013204792464632446976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53407442379107799521017016274657171334563982531743250619017061761833560015709367259954716851751913733394952812539573182380588859484184516282368495645605443302374506496 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) + ((q11EdgeS002G011082F00LogUp - q11EdgeS002G011082F00LogDown) / q11EdgeS002G011082F00LogDown)) + ((q11EdgeS002G011082F00LogK : Rat) * L2.hi))) = N3.frac (2340003063243) 1099511627776 := root129_rup_cert (2340003063243 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G011082F00LogPositive.lo = N3.frac (2340003063241) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G011082F00LogPositive.hi = N3.frac (2340003063243) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2340003063241 : Int) * 1099511627776 = (2340003063241 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) + ((q11EdgeS002G011082F00LogK : Rat) * L2.lo))) = q11EdgeS002G011082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2340003063243 : Int) * 1099511627776 = (2340003063243 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082F00LogY * q11EdgeS002G011082F00LogP6) / ((1 : Rat) - (q11EdgeS002G011082F00LogY ^ 2))))) + ((q11EdgeS002G011082F00LogUp - q11EdgeS002G011082F00LogDown) / q11EdgeS002G011082F00LogDown)) + ((q11EdgeS002G011082F00LogK : Rat) * L2.hi))) = q11EdgeS002G011082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G011082F00LogValue : QI := ⟨((2340003063241 : Rat) / 1099511627776), ((2340003063243 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082F00LogValue_exact : logI q11EdgeS002G011082F00LogArgument = q11EdgeS002G011082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082F00LogArgument q11EdgeS002G011082F00LogK q11EdgeS002G011082F00LogPositive q11EdgeS002G011082F00LogValue q11EdgeS002G011082F00LogK_exact q11EdgeS002G011082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F00LogArgument = N3.frac (51776883235518778092182485945918521203721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (51776883235518778092182485945918521203721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51776883235518778092182485945918521203720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F00LogPositive.lo = N3.frac (2340003063241) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G011082F00LogPositive.hi = N3.frac (2340003063243) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G011082F00LogValue.lo = N3.frac (2340003063241) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G011082F00LogValue.hi = N3.frac (2340003063243) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2340003063241 : Int) * 1099511627776 = (2340003063241 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G011082F00LogPositive.lo = q11EdgeS002G011082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2340003063243 : Int) * 1099511627776 = (2340003063243 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G011082F00LogPositive.hi = q11EdgeS002G011082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082F00AtanMagnitude : Rat := ((10818930432770695241 : Rat) / 598867918750000000)
def q11EdgeS002G011082F00AtanReduced : Rat := ((598867918750000000 : Rat) / 10818930432770695241)
def q11EdgeS002G011082F00AtanRatio : Rat := ((598867918750000000 : Rat) / 10818930432770695241)
def q11EdgeS002G011082F00AtanDown : Rat := ((60862045861 : Rat) / 1099511627776)
def q11EdgeS002G011082F00AtanUp : Rat := ((30431022931 : Rat) / 549755813888)
def q11EdgeS002G011082F00AtanIndex : Nat := 0
theorem q11EdgeS002G011082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082F00AtanArgument = q11EdgeS002G011082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082F00AtanArgument = N3.frac (10818930432770695241) (598867918750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (598867918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598867918749999999 rfl
  have hInt5 : (0 : Int) * 598867918750000000 ≤ (10818930432770695241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10818930432770695241 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082F00AtanMagnitude = N3.frac (10818930432770695241) (598867918750000000) := rfl
  have hInt8 : (598867918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (598867918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10818930432770695241 : Int) * 598867918750000000 = (10818930432770695241 : Int) * 598867918750000000 := rfl
  have hBridge11 : q11EdgeS002G011082F00AtanArgument = q11EdgeS002G011082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082F00AtanMagnitude = q11EdgeS002G011082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G011082F00AtanMagnitude = N3.frac (10818930432770695241) (598867918750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (598867918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598867918749999999 rfl
  have hInt5 : (1 : Int) * 598867918750000000 < (10818930432770695241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10220062514020695240 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (598867918750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 598867918750000000 * (10818930432770695241 : Int) = (598867918750000000 : Int) * 1 * (10818930432770695241 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082F00AtanMagnitude) = N3.frac (598867918750000000) (10818930432770695241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082F00AtanReduced = N3.frac (598867918750000000) (10818930432770695241) := rfl
  have hInt14 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (598867918750000000 : Int) * 10818930432770695241 = (598867918750000000 : Int) * 10818930432770695241 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082F00AtanMagnitude) = q11EdgeS002G011082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082F00AtanIndex_exact : atIdx q11EdgeS002G011082F00AtanReduced = q11EdgeS002G011082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G011082F00AtanReduced = N3.frac (598867918750000000) (10818930432770695241) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10818930432770695241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10818930432770695240 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (598867918750000000 : Int) * 8 < (1 : Int) * 10818930432770695241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6027987082770695240 rfl
  have hBridge13 : q11EdgeS002G011082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082F00AtanIndex]
theorem q11EdgeS002G011082F00AtanRatio_exact : (q11EdgeS002G011082F00AtanReduced - (q11EdgeS002G011082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082F00AtanReduced * ((q11EdgeS002G011082F00AtanIndex : Rat) / 4)) = q11EdgeS002G011082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G011082F00AtanReduced = N3.frac (598867918750000000) (10818930432770695241) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((598867918750000000 : Int) * 1 - (0 : Int) * 10818930432770695241) * (10818930432770695241 : Int) = (598867918750000000 : Int) * 10818930432770695241 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082F00AtanReduced - ((q11EdgeS002G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (598867918750000000) (10818930432770695241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (598867918750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10818930432770695241 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082F00AtanReduced * ((q11EdgeS002G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082F00AtanReduced * ((q11EdgeS002G011082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (598867918750000000 : Int) * 1 * (10818930432770695241 : Int) = (598867918750000000 : Int) * 10818930432770695241 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F00AtanReduced - ((q11EdgeS002G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F00AtanReduced * ((q11EdgeS002G011082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (598867918750000000) (10818930432770695241) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082F00AtanRatio = N3.frac (598867918750000000) (10818930432770695241) := rfl
  have hInt35 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10818930432770695241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (598867918750000000 : Int) * 10818930432770695241 = (598867918750000000 : Int) * 10818930432770695241 := rfl
  have hBridge38 : ((q11EdgeS002G011082F00AtanReduced - ((q11EdgeS002G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082F00AtanReduced * ((q11EdgeS002G011082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082F00AtanDown_exact : rdn q11EdgeS002G011082F00AtanRatio = q11EdgeS002G011082F00AtanDown := by
  have hBridge1 : q11EdgeS002G011082F00AtanRatio = N3.frac (598867918750000000) (10818930432770695241) := rfl
  have hInt2 : 0 < (10818930432770695241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (60862045861 : Int) * 10818930432770695241 ≤ (598867918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1379180145403552499 rfl
  have hInt4 : (598867918750000000 : Int) * 1099511627776 < ((60862045861 : Int)+1) * 10818930432770695241 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9439750287367142741 rfl
  have hBridge5 : (rdn q11EdgeS002G011082F00AtanRatio) = N3.frac (60862045861) 1099511627776 := root129_rdn_cert (60862045861 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60862045861 : Int) * 1099511627776 = (60862045861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082F00AtanRatio) = q11EdgeS002G011082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082F00AtanUp_exact : rup q11EdgeS002G011082F00AtanRatio = q11EdgeS002G011082F00AtanUp := by
  have hBridge1 : q11EdgeS002G011082F00AtanRatio = N3.frac (598867918750000000) (10818930432770695241) := rfl
  have hInt2 : 0 < (10818930432770695241 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((60862045862 : Int)-1) * 10818930432770695241 < (598867918750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1379180145403552498 rfl
  have hInt4 : (598867918750000000 : Int) * 1099511627776 ≤ (60862045862 : Int) * 10818930432770695241 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9439750287367142742 rfl
  have hBridge5 : (rup q11EdgeS002G011082F00AtanRatio) = N3.frac (60862045862) 1099511627776 := root129_rup_cert (60862045862 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082F00AtanUp = N3.frac (30431022931) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60862045862 : Int) * 549755813888 = (30431022931 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082F00AtanRatio) = q11EdgeS002G011082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082F00AtanH0 : Rat := ((8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G011082F00AtanH1 : Rat := ((2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G011082F00AtanH2 : Rat := ((1221751615658592849314461417461460772014751973995116141206954426940234315693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G011082F00AtanH3 : Rat := ((144344713645722888063925775375102752197589947208015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G011082F00AtanH4 : Rat := ((13264846318123442716686047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082F00AtanP1 : Rat := ((3704188626386467231321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082F00AtanP2 : Rat := ((13721013379850862921311275230776919323405041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082F00AtanP3 : Rat := ((50825221704140106061235718196491256126334729801969796789524489161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082F00AtanP4 : Rat := ((188266208170046400695738031040945202546972880413169816085541822675949006688178544211681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082F00AtanP5 : Rat := ((697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082F00AtanP6 : Rat := ((2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082F00AtanH6_exact : hsum (-q11EdgeS002G011082F00AtanDown ^ 2) 6 0 = q11EdgeS002G011082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge8 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (-3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082F00AtanH5_exact : hsum (-q11EdgeS002G011082F00AtanDown ^ 2) 5 1 = q11EdgeS002G011082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge8 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (-3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3704188626386467231321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH6)) = q11EdgeS002G011082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F00AtanDown ^ 2) 5 0 q11EdgeS002G011082F00AtanH6 q11EdgeS002G011082F00AtanH5 q11EdgeS002G011082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_959650cd444fd32f : q11EdgeS002G011082F00AtanH4 = N3.frac (13264846318123442716686047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanH4_exact : hsum (-q11EdgeS002G011082F00AtanDown ^ 2) 4 2 = q11EdgeS002G011082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge8 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (-3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F00AtanH4 = N3.frac (13264846318123442716686047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_959650cd444fd32f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3704188626386467231321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3704188626386467231321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH5) = N3.frac (-3704188626386467231321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3704188626386467231321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264846318123442716686047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH5)) = N3.frac (13264846318123442716686047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264846318123442716686047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264846318123442716686047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH5)) = q11EdgeS002G011082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F00AtanDown ^ 2) 4 1 q11EdgeS002G011082F00AtanH5 q11EdgeS002G011082F00AtanH4 q11EdgeS002G011082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ec5132895219006 : q11EdgeS002G011082F00AtanH3 = N3.frac (144344713645722888063925775375102752197589947208015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanH3_exact : hsum (-q11EdgeS002G011082F00AtanDown ^ 2) 3 3 = q11EdgeS002G011082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge8 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (-3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F00AtanH3 = N3.frac (144344713645722888063925775375102752197589947208015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ec5132895219006
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F00AtanH4 = N3.frac (13264846318123442716686047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_959650cd444fd32f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3704188626386467231321 : Int) * (13264846318123442716686047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-49135492862357262605574723401323821192482078087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH4) = N3.frac (-49135492862357262605574723401323821192482078087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-49135492862357262605574723401323821192482078087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144344713645722888063925775375102752197589947208015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH4)) = N3.frac (144344713645722888063925775375102752197589947208015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144344713645722888063925775375102752197589947208015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144344713645722888063925775375102752197589947208015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH4)) = q11EdgeS002G011082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F00AtanDown ^ 2) 3 2 q11EdgeS002G011082F00AtanH4 q11EdgeS002G011082F00AtanH3 q11EdgeS002G011082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1014c187d6f55da7 : q11EdgeS002G011082F00AtanH2 = N3.frac (1221751615658592849314461417461460772014751973995116141206954426940234315693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanH2_exact : hsum (-q11EdgeS002G011082F00AtanDown ^ 2) 2 4 = q11EdgeS002G011082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge8 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (-3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F00AtanH2 = N3.frac (1221751615658592849314461417461460772014751973995116141206954426940234315693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1014c187d6f55da7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F00AtanH3 = N3.frac (144344713645722888063925775375102752197589947208015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ec5132895219006
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3704188626386467231321 : Int) * (144344713645722888063925775375102752197589947208015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-534680046565498217352750110676351890738873307937559354263734111110237815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH3) = N3.frac (-534680046565498217352750110676351890738873307937559354263734111110237815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-534680046565498217352750110676351890738873307937559354263734111110237815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221751615658592849314461417461460772014751973995116141206954426940234315693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH3)) = N3.frac (1221751615658592849314461417461460772014751973995116141206954426940234315693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221751615658592849314461417461460772014751973995116141206954426940234315693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221751615658592849314461417461460772014751973995116141206954426940234315693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH3)) = q11EdgeS002G011082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F00AtanDown ^ 2) 2 3 q11EdgeS002G011082F00AtanH3 q11EdgeS002G011082F00AtanH2 q11EdgeS002G011082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9548ef19d66e3780 : q11EdgeS002G011082F00AtanH1 = N3.frac (2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanH1_exact : hsum (-q11EdgeS002G011082F00AtanDown ^ 2) 1 5 = q11EdgeS002G011082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge8 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (-3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F00AtanH1 = N3.frac (2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9548ef19d66e3780
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F00AtanH2 = N3.frac (1221751615658592849314461417461460772014751973995116141206954426940234315693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1014c187d6f55da7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3704188626386467231321 : Int) * (1221751615658592849314461417461460772014751973995116141206954426940234315693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4525598438991850095861094768333949241934831275064549384166222426640452890615120437342868771420453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH2) = N3.frac (-4525598438991850095861094768333949241934831275064549384166222426640452890615120437342868771420453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4525598438991850095861094768333949241934831275064549384166222426640452890615120437342868771420453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH2)) = N3.frac (2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH2)) = q11EdgeS002G011082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F00AtanDown ^ 2) 1 4 q11EdgeS002G011082F00AtanH2 q11EdgeS002G011082F00AtanH1 q11EdgeS002G011082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_dcfa9fa1fc1925db : q11EdgeS002G011082F00AtanH0 = N3.frac (8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanH0_exact : hsum (-q11EdgeS002G011082F00AtanDown ^ 2) 0 6 = q11EdgeS002G011082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge8 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (-3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082F00AtanH0 = N3.frac (8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcfa9fa1fc1925db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082F00AtanH1 = N3.frac (2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9548ef19d66e3780
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3704188626386467231321 : Int) * (2462539428049659295070388975857498743124188892046869399904666834608023330386024714839178341640324827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9121710541409784118752063428430341252400084450486998156807488546621296521676448738849038453985009204591102283497788306467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH1) = N3.frac (-9121710541409784118752063428430341252400084450486998156807488546621296521676448738849038453985009204591102283497788306467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9121710541409784118752063428430341252400084450486998156807488546621296521676448738849038453985009204591102283497788306467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH1)) = N3.frac (8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082F00AtanDown ^ 2)) * q11EdgeS002G011082F00AtanH1)) = q11EdgeS002G011082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082F00AtanDown ^ 2) 0 5 q11EdgeS002G011082F00AtanH1 q11EdgeS002G011082F00AtanH0 q11EdgeS002G011082F00AtanH1_exact hBridge33
theorem q11EdgeS002G011082F00AtanP0_exact : (q11EdgeS002G011082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e2910a09c1541f5 : q11EdgeS002G011082F00AtanP1 = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanP1_exact : (q11EdgeS002G011082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G011082F00AtanP1 = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e2910a09c1541f5
  have hBridge2 : q11EdgeS002G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge10 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3704188626386467231321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F00AtanP0 * (q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3704188626386467231321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3704188626386467231321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F00AtanP0 * (q11EdgeS002G011082F00AtanDown ^ 2)) = q11EdgeS002G011082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00AtanDown ^ 2) 0 q11EdgeS002G011082F00AtanP0 q11EdgeS002G011082F00AtanP1 q11EdgeS002G011082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd1cc952d2f017bb : q11EdgeS002G011082F00AtanP2 = N3.frac (13721013379850862921311275230776919323405041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanP2_exact : (q11EdgeS002G011082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G011082F00AtanP2 = N3.frac (13721013379850862921311275230776919323405041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd1cc952d2f017bb
  have hBridge2 : q11EdgeS002G011082F00AtanP1 = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e2910a09c1541f5
  have hBridge3 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge10 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3704188626386467231321 : Int) * (3704188626386467231321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13721013379850862921311275230776919323405041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F00AtanP1 * (q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (13721013379850862921311275230776919323405041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13721013379850862921311275230776919323405041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13721013379850862921311275230776919323405041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F00AtanP1 * (q11EdgeS002G011082F00AtanDown ^ 2)) = q11EdgeS002G011082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00AtanDown ^ 2) 1 q11EdgeS002G011082F00AtanP1 q11EdgeS002G011082F00AtanP2 q11EdgeS002G011082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ce96f2dc5780595 : q11EdgeS002G011082F00AtanP3 = N3.frac (50825221704140106061235718196491256126334729801969796789524489161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanP3_exact : (q11EdgeS002G011082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G011082F00AtanP3 = N3.frac (50825221704140106061235718196491256126334729801969796789524489161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ce96f2dc5780595
  have hBridge2 : q11EdgeS002G011082F00AtanP2 = N3.frac (13721013379850862921311275230776919323405041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd1cc952d2f017bb
  have hBridge3 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge10 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13721013379850862921311275230776919323405041 : Int) * (3704188626386467231321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (50825221704140106061235718196491256126334729801969796789524489161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F00AtanP2 * (q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (50825221704140106061235718196491256126334729801969796789524489161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50825221704140106061235718196491256126334729801969796789524489161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (50825221704140106061235718196491256126334729801969796789524489161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F00AtanP2 * (q11EdgeS002G011082F00AtanDown ^ 2)) = q11EdgeS002G011082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00AtanDown ^ 2) 2 q11EdgeS002G011082F00AtanP2 q11EdgeS002G011082F00AtanP3 q11EdgeS002G011082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b87aebf245e293b7 : q11EdgeS002G011082F00AtanP4 = N3.frac (188266208170046400695738031040945202546972880413169816085541822675949006688178544211681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanP4_exact : (q11EdgeS002G011082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G011082F00AtanP4 = N3.frac (188266208170046400695738031040945202546972880413169816085541822675949006688178544211681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b87aebf245e293b7
  have hBridge2 : q11EdgeS002G011082F00AtanP3 = N3.frac (50825221704140106061235718196491256126334729801969796789524489161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ce96f2dc5780595
  have hBridge3 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge10 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50825221704140106061235718196491256126334729801969796789524489161 : Int) * (3704188626386467231321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (188266208170046400695738031040945202546972880413169816085541822675949006688178544211681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F00AtanP3 * (q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (188266208170046400695738031040945202546972880413169816085541822675949006688178544211681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (188266208170046400695738031040945202546972880413169816085541822675949006688178544211681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (188266208170046400695738031040945202546972880413169816085541822675949006688178544211681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F00AtanP3 * (q11EdgeS002G011082F00AtanDown ^ 2)) = q11EdgeS002G011082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00AtanDown ^ 2) 3 q11EdgeS002G011082F00AtanP3 q11EdgeS002G011082F00AtanP4 q11EdgeS002G011082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_585335746151e5fa : q11EdgeS002G011082F00AtanP5 = N3.frac (697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanP5_exact : (q11EdgeS002G011082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G011082F00AtanP5 = N3.frac (697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_585335746151e5fa
  have hBridge2 : q11EdgeS002G011082F00AtanP4 = N3.frac (188266208170046400695738031040945202546972880413169816085541822675949006688178544211681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b87aebf245e293b7
  have hBridge3 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge10 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (188266208170046400695738031040945202546972880413169816085541822675949006688178544211681 : Int) * (3704188626386467231321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F00AtanP4 * (q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F00AtanP4 * (q11EdgeS002G011082F00AtanDown ^ 2)) = q11EdgeS002G011082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00AtanDown ^ 2) 4 q11EdgeS002G011082F00AtanP4 q11EdgeS002G011082F00AtanP5 q11EdgeS002G011082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bfa9b3abb0d54b58 : q11EdgeS002G011082F00AtanP6 = N3.frac (2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanP6_exact : (q11EdgeS002G011082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G011082F00AtanP6 = N3.frac (2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bfa9b3abb0d54b58
  have hBridge2 : q11EdgeS002G011082F00AtanP5 = N3.frac (697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_585335746151e5fa
  have hBridge3 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (60862045861 : Int) * (60862045861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3704188626386467231321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082F00AtanDown ^ 2) = (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanDown) := pow_two q11EdgeS002G011082F00AtanDown
  have hBridge10 : (q11EdgeS002G011082F00AtanDown ^ 2) = N3.frac (3704188626386467231321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (697373547036392871572172163698487404544881222372127979893526031971545312638074840117107370102310746617260601 : Int) * (3704188626386467231321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082F00AtanP5 * (q11EdgeS002G011082F00AtanDown ^ 2)) = N3.frac (2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082F00AtanP5 * (q11EdgeS002G011082F00AtanDown ^ 2)) = q11EdgeS002G011082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082F00AtanDown ^ 2) 5 q11EdgeS002G011082F00AtanP5 q11EdgeS002G011082F00AtanP6 q11EdgeS002G011082F00AtanP5_exact hBridge19
def q11EdgeS002G011082F00AtanSeries : QI := ⟨((8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Rat) / (45045 * 2 ^ 520)), ((8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082F00AtanShifted : QI := ⟨((8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Rat) / (45045 * 2 ^ 520)), ((8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082F00AtanPositive : QI := ⟨((4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G011082F00AtanValue : QI := ⟨((833154413697 : Rat) / 549755813888), ((416577206849 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_8f38cd004f21a1b9 : q11EdgeS002G011082F00AtanSeries.lo = N3.frac (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a7272a0ae2d916b : q11EdgeS002G011082F00AtanSeries.hi = N3.frac (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanSeries_exact : atser q11EdgeS002G011082F00AtanRatio = q11EdgeS002G011082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082F00AtanRatio q11EdgeS002G011082F00AtanDown q11EdgeS002G011082F00AtanUp q11EdgeS002G011082F00AtanH0 q11EdgeS002G011082F00AtanP6 q11EdgeS002G011082F00AtanSeries
    q11EdgeS002G011082F00AtanDown_exact q11EdgeS002G011082F00AtanUp_exact q11EdgeS002G011082F00AtanH0_exact q11EdgeS002G011082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F00AtanDown = N3.frac (60862045861) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082F00AtanUp = N3.frac (30431022931) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G011082F00AtanH0 = N3.frac (8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dcfa9fa1fc1925db
  have hBridge7 : q11EdgeS002G011082F00AtanP6 = N3.frac (2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bfa9b3abb0d54b58
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (60862045861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60862045861 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (60862045861 : Int) * (8938374117029728479039007867562005803300030487702772473801427181866722713766678290652872110661692576720813388602072276241373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (544007735433438715791649874043498611461594600685264334837350882150024465395037950179348190030459800660265405450322137556239104231607153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanH0) = N3.frac (544007735433438715791649874043498611461594600685264334837350882150024465395037950179348190030459800660265405450322137556239104231607153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (60862045861 : Int) * (2583203161274994506864778784789065241853910141101864720630914243012438264665853321327689762341400148667948380251681296938006483921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (157219029269798894909327245725451937961033735669914671699656655512581116457524420683345023724802486587180892379658493816596909498315261100981 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanP6) = N3.frac (157219029269798894909327245725451937961033735669914671699656655512581116457524420683345023724802486587180892379658493816596909498315261100981) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (157219029269798894909327245725451937961033735669914671699656655512581116457524420683345023724802486587180892379658493816596909498315261100981 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (157219029269798894909327245725451937961033735669914671699656655512581116457524420683345023724802486587180892379658493816596909498315261100981 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanP6) / (13 : Rat)) = N3.frac (157219029269798894909327245725451937961033735669914671699656655512581116457524420683345023724802486587180892379658493816596909498315261100981) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((544007735433438715791649874043498611461594600685264334837350882150024465395037950179348190030459800660265405450322137556239104231607153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (157219029269798894909327245725451937961033735669914671699656655512581116457524420683345023724802486587180892379658493816596909498315261100981 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanH0) - ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanP6) / (13 : Rat))) = N3.frac (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((544007735433438715791649874043498611461594600685264334837350882150024465395037950179348190030459800660265405450322137556239104231607153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (157219029269798894909327245725451937961033735669914671699656655512581116457524420683345023724802486587180892379658493816596909498315261100981 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8549644966662387728957399959036980044809098484632580417567553957912367050888691424413367389664253153002435539297443118577895618068067600043209495202013168299229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanH0) + ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanP6) / (13 : Rat))) = N3.frac (8549644966662387728957399959036980044809098484632580417567553957912367050888691424413367389664253153002435539297443118577895618068067600043209495202013168299229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30431022931 : Int) * 1099511627776 - (60862045861 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G011082F00AtanUp - q11EdgeS002G011082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8549644966662387728957399959036980044809098484632580417567553957912367050888691424413367389664253153002435539297443118577895618068067600043209495202013168299229 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanH0) + ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F00AtanUp - q11EdgeS002G011082F00AtanDown)) = N3.frac (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082F00AtanSeries.lo = N3.frac (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f38cd004f21a1b9
  have hBridge52 : q11EdgeS002G011082F00AtanSeries.hi = N3.frac (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a7272a0ae2d916b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanH0) - ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanP6) / (13 : Rat))) = q11EdgeS002G011082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanH0) + ((q11EdgeS002G011082F00AtanDown * q11EdgeS002G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G011082F00AtanUp - q11EdgeS002G011082F00AtanDown)) = q11EdgeS002G011082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ceb3b24bda43524 : q11EdgeS002G011082F00AtanShifted.lo = N3.frac (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04bb0d28dbf17874 : q11EdgeS002G011082F00AtanShifted.hi = N3.frac (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanShifted_exact : atanS q11EdgeS002G011082F00AtanReduced = q11EdgeS002G011082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082F00AtanReduced q11EdgeS002G011082F00AtanRatio q11EdgeS002G011082F00AtanIndex q11EdgeS002G011082F00AtanSeries q11EdgeS002G011082F00AtanShifted
    q11EdgeS002G011082F00AtanIndex_exact q11EdgeS002G011082F00AtanRatio_exact q11EdgeS002G011082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F00AtanSeries.lo = N3.frac (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f38cd004f21a1b9
  have hBridge5 : q11EdgeS002G011082F00AtanSeries.hi = N3.frac (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a7272a0ae2d916b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082F00AtanSeries.lo) = N3.frac (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082F00AtanSeries.hi) = N3.frac (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082F00AtanShifted.lo = N3.frac (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ceb3b24bda43524
  have hBridge17 : q11EdgeS002G011082F00AtanShifted.hi = N3.frac (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04bb0d28dbf17874
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082F00AtanSeries.lo) = q11EdgeS002G011082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082F00AtanSeries.hi) = q11EdgeS002G011082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_410f56328fcb513b : q11EdgeS002G011082F00AtanPositive.lo = N3.frac (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a250effa26fabbdd : q11EdgeS002G011082F00AtanPositive.hi = N3.frac (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082F00AtanPositive_exact : atanP q11EdgeS002G011082F00AtanMagnitude = q11EdgeS002G011082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082F00AtanMagnitude q11EdgeS002G011082F00AtanReduced q11EdgeS002G011082F00AtanShifted q11EdgeS002G011082F00AtanPositive
    q11EdgeS002G011082F00AtanReduced_exact q11EdgeS002G011082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F00AtanMagnitude = N3.frac (10818930432770695241) (598867918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (598867918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598867918749999999 rfl
  have hInt7 : (1 : Int) * 598867918750000000 < (10818930432770695241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10220062514020695240 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082F00AtanShifted.lo = N3.frac (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ceb3b24bda43524
  have hBridge24 : q11EdgeS002G011082F00AtanShifted.hi = N3.frac (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04bb0d28dbf17874
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8549644966803006892406383829099564092025131660875026020903897583402817776135016294388503732022572341414930535138337522690259379396393054107683036013635009277149 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F00AtanShifted.hi) = N3.frac (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8549644966662386639429527119330638323171285607250650347603765765403692172268068722226230339020017817421421126416211069414311427034705451026626671877253738500899 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F00AtanShifted.lo) = N3.frac (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082F00AtanPositive.lo = N3.frac (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_410f56328fcb513b
  have hBridge46 : q11EdgeS002G011082F00AtanPositive.hi = N3.frac (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a250effa26fabbdd
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082F00AtanShifted.hi) = q11EdgeS002G011082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082F00AtanShifted.lo) = q11EdgeS002G011082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082F00AtanValue_exact : atanI q11EdgeS002G011082F00AtanArgument = q11EdgeS002G011082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082F00AtanArgument q11EdgeS002G011082F00AtanMagnitude q11EdgeS002G011082F00AtanPositive q11EdgeS002G011082F00AtanValue
    q11EdgeS002G011082F00AtanMagnitude_exact q11EdgeS002G011082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F00AtanArgument = N3.frac (10818930432770695241) (598867918750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (598867918750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598867918749999999 rfl
  have hInt7 : (0 : Int) * 598867918750000000 ≤ (10818930432770695241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10818930432770695241 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082F00AtanPositive.lo = N3.frac (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_410f56328fcb513b
  have hBridge10 : q11EdgeS002G011082F00AtanPositive.hi = N3.frac (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a250effa26fabbdd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1666308827394 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 364823313855001764452773783538036447404861492693223532656137407662482230686153351872319183154721087819454537457457307364995605473872309574602216636089513920112748749737951232 rfl
  have hInt13 : (4469203059307459514542140420727278069147248034708782428793592354322964559069228380326627963450069397989463917919862948237471498849919268848959148636795929478165424955950686807 : Int) * 1099511627776 < ((1666308827394 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2584174284798632446242108814333947628827111326586973536189359785855324706494817954622018843021685967357779276273061560607208220948315841027141453869179324479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G011082F00AtanPositive.lo) = N3.frac (1666308827394) 1099511627776 := root129_rdn_cert (1666308827394 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1666308827396 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 364846179122863329826975810795918527974759820163047423128449577194326423521759657906687097480371484290451173958001434863926478484112628143840352199674160825878453218101428223 rfl
  have hInt17 : (4469203059310141633029496964006361016980924284353270364183681124249732167412016725443430281541326933278525677034245015047093857805841600491238997956444659972237261289434062249 : Int) * 1099511627776 ≤ (1666308827396 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2584151419530770880867906787076065548257212999117149645717047616323480513659211648587650928696035570886782639772517433108277347938075522457903318305594677574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G011082F00AtanPositive.hi) = N3.frac (1666308827396) 1099511627776 := root129_rup_cert (1666308827396 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082F00AtanValue.lo = N3.frac (833154413697) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G011082F00AtanValue.hi = N3.frac (416577206849) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1666308827394 : Int) * 549755813888 = (833154413697 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082F00AtanPositive.lo) = q11EdgeS002G011082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1666308827396 : Int) * 274877906944 = (416577206849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082F00AtanPositive.hi) = q11EdgeS002G011082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082F00 : EV := ⟨⟨((235451004607 : Rat) / 549755813888), ((235451004609 : Rat) / 549755813888)⟩, ⟨((2340003063241 : Rat) / 2199023255552), ((2340003063243 : Rat) / 2199023255552)⟩, ⟨((833154413697 : Rat) / 549755813888), ((416577206849 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G011082F00AtU_exact : edge q11EdgeS002G011082F00U q11EdgeS002G011082Y = q11EdgeS002G011082F00 := by
  refine q11Edge082_exact q11EdgeS002G011082F00U q11EdgeS002G011082Y q11EdgeS002G011082F00LogArgument q11EdgeS002G011082F00AtanArgument q11EdgeS002G011082F00LogValue q11EdgeS002G011082F00AtanValue q11EdgeS002G011082F00
    q11EdgeS002G011082F00LogArgument_exact q11EdgeS002G011082F00AtanArgument_exact q11EdgeS002G011082F00LogValue_exact q11EdgeS002G011082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082F00U = N3.frac (227197539088184600061) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (227197539088184600061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227197539088184600061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082F00LogValue.lo = N3.frac (2340003063241) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G011082F00LogValue.hi = N3.frac (2340003063243) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2340003063241 : Int) * (2199023255552 : Int) = (2340003063241 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.lo) = N3.frac (2340003063241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2340003063243 : Int) * (2199023255552 : Int) = (2340003063243 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.hi) = N3.frac (2340003063243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082F00AtanValue.lo = N3.frac (833154413697) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G011082F00AtanValue.hi = N3.frac (416577206849) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2340003063241 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (140979807689 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.lo) - (1 : Rat)) = N3.frac (140979807689) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (227197539088184600061 : Int) * (140979807689 : Int) * (172647617212574250553720176640000 : Int) = (32030265368066325328731157669029 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.lo) - (1 : Rat))) = N3.frac (32030265368066325328731157669029) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (833154413697 : Int) * (539523803789294532980375552 : Int) = (130974230553625956818671875 : Int) * 15702209312855689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082F00AtanValue.lo) = N3.frac (130974230553625956818671875) (539523803789294532980375552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539523803789294532980375552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((32030265368066325328731157669029 : Int) * 539523803789294532980375552 + (130974230553625956818671875 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (73942019145226631510706157669029 : Int) * 172647617212574250553720176640000 * 539523803789294532980375552 := rfl
  have hBridge57 : ((q11EdgeS002G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F00AtanValue.lo)) = N3.frac (73942019145226631510706157669029) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2340003063243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (140979807691 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.hi) - (1 : Rat)) = N3.frac (140979807691) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (227197539088184600061 : Int) * (140979807691 : Int) * (172647617212574250553720176640000 : Int) = (32030265368520720406907526869151 : Int) * 78511046564278445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.hi) - (1 : Rat))) = N3.frac (32030265368520720406907526869151) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269761901894647266490187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (416577206849 : Int) * (269761901894647266490187776 : Int) = (65487115276891579823671875 : Int) * 15702209312855689 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082F00AtanValue.hi) = N3.frac (65487115276891579823671875) (269761901894647266490187776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269761901894647266490187776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172647617212574250553720176640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((32030265368520720406907526869151 : Int) * 269761901894647266490187776 + (65487115276891579823671875 : Int) * 172647617212574250553720176640000) * (172647617212574250553720176640000 : Int) = (73942019145731331494057526869151 : Int) * 172647617212574250553720176640000 * 269761901894647266490187776 := rfl
  have hBridge77 : ((q11EdgeS002G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F00AtanValue.hi)) = N3.frac (73942019145731331494057526869151) (172647617212574250553720176640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (470902009214 : Int) * 172647617212574250553720176640000 ≤ (73942019145226631510706157669029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1505021854778167793594090389504 rfl
  have hInt80 : (73942019145226631510706157669029 : Int) * 1099511627776 < ((470902009214 : Int)+1) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171142595357796082760126086250495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F00AtanValue.lo))) = N3.frac (470902009214) 1099511627776 := root129_rdn_cert (470902009214 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172647617212574250553720176640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((470902009218 : Int)-1) * 172647617212574250553720176640000 < (73942019145731331494057526869151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38485670450239465116924878258175 rfl
  have hInt84 : (73942019145731331494057526869151 : Int) * 1099511627776 ≤ (470902009218 : Int) * 172647617212574250553720176640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134161946762334785436795298381824 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F00AtanValue.hi))) = N3.frac (470902009218) 1099511627776 := root129_rup_cert (470902009218 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082F00.g.lo = N3.frac (235451004607) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (470902009214 : Int) * 549755813888 = (235451004607 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F00AtanValue.lo))) = q11EdgeS002G011082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082F00.g.hi = N3.frac (235451004609) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (470902009218 : Int) * 549755813888 = (235451004609 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082F00AtanValue.hi))) = q11EdgeS002G011082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082F00.l.lo = N3.frac (2340003063241) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2340003063241 : Int) * 2199023255552 = (2340003063241 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.lo) = q11EdgeS002G011082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082F00.l.hi = N3.frac (2340003063243) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2340003063243 : Int) * 2199023255552 = (2340003063243 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082F00LogValue.hi) = q11EdgeS002G011082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082F00.a.lo = N3.frac (833154413697) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (833154413697 : Int) * 549755813888 = (833154413697 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G011082F00AtanValue.lo = q11EdgeS002G011082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082F00.a.hi = N3.frac (416577206849) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (416577206849 : Int) * 274877906944 = (416577206849 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G011082F00AtanValue.hi = q11EdgeS002G011082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082F00_exact : edge (q11EdgeS002G011082X + frequencyEdge 0) q11EdgeS002G011082Y = q11EdgeS002G011082F00 := by
  rw [q11EdgeS002G011082F00U_exact]
  exact q11EdgeS002G011082F00AtU_exact

end Li2Lean.P0.Q11Data
end
