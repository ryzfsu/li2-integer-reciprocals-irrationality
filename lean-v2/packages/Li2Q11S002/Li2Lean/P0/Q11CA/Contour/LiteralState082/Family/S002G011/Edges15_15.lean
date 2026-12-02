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
def q11EdgeS002G011082E2U : Rat := ((30919922677488487561 : Rat) / 78511046564278445000)
def q11EdgeS002G011082E2LogArgument : Rat := ((1114203086173475702847893761691251728721 : Rat) / 6163984432618298222817103491618025000000)
def q11EdgeS002G011082E2AtanArgument : Rat := ((30919922677488487561 : Rat) / 12576226293750000000)
theorem q11EdgeS002G011082E2U_exact : q11EdgeS002G011082X - 2 = q11EdgeS002G011082E2U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 1 - (2 : Int) * 78511046564278445000) * (78511046564278445000 : Int) = (30919922677488487561 : Int) * 78511046564278445000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082X - (2 : Rat)) = N3.frac (30919922677488487561) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082E2U = N3.frac (30919922677488487561) (78511046564278445000) := rfl
  have hInt9 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30919922677488487561 : Int) * 78511046564278445000 = (30919922677488487561 : Int) * 78511046564278445000 := rfl
  have hBridge12 : (q11EdgeS002G011082X - (2 : Rat)) = q11EdgeS002G011082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082E2LogArgument_exact : q11EdgeS002G011082E2U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082E2LogArgument := by
  have hBridge1 : q11EdgeS002G011082E2U = N3.frac (30919922677488487561) (78511046564278445000) := rfl
  have hInt2 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30919922677488487561 : Int) * (30919922677488487561 : Int) * (6163984432618298222817103491618025000000 : Int) = (956041618381866841558831261691251728721 : Int) * 78511046564278445000 * 78511046564278445000 := rfl
  have hBridge6 : (q11EdgeS002G011082E2U * q11EdgeS002G011082E2U) = N3.frac (956041618381866841558831261691251728721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2U ^ 2) = (q11EdgeS002G011082E2U * q11EdgeS002G011082E2U) := pow_two q11EdgeS002G011082E2U
  have hBridge8 : (q11EdgeS002G011082E2U ^ 2) = N3.frac (956041618381866841558831261691251728721) (6163984432618298222817103491618025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((956041618381866841558831261691251728721 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 6163984432618298222817103491618025000000) * (6163984432618298222817103491618025000000 : Int) = (1114203086173475702847893761691251728721 : Int) * 6163984432618298222817103491618025000000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082E2U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (1114203086173475702847893761691251728721) (6163984432618298222817103491618025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082E2LogArgument = N3.frac (1114203086173475702847893761691251728721) (6163984432618298222817103491618025000000) := rfl
  have hInt23 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1114203086173475702847893761691251728721 : Int) * 6163984432618298222817103491618025000000 = (1114203086173475702847893761691251728721 : Int) * 6163984432618298222817103491618025000000 := rfl
  have hBridge26 : ((q11EdgeS002G011082E2U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082E2AtanArgument_exact : q11EdgeS002G011082E2U / q11EdgeS002G011082Y = q11EdgeS002G011082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G011082E2U = N3.frac (30919922677488487561) (78511046564278445000) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30919922677488487561 : Int) * 15702209312855689 * (12576226293750000000 : Int) = (30919922677488487561 : Int) * 78511046564278445000 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082E2U / q11EdgeS002G011082Y) = N3.frac (30919922677488487561) (12576226293750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082E2AtanArgument = N3.frac (30919922677488487561) (12576226293750000000) := rfl
  have hInt10 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30919922677488487561 : Int) * 12576226293750000000 = (30919922677488487561 : Int) * 12576226293750000000 := rfl
  have hBridge13 : (q11EdgeS002G011082E2U / q11EdgeS002G011082Y) = q11EdgeS002G011082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082E2LogK : Int := -2
def q11EdgeS002G011082E2LogDown : Rat := ((794991786461 : Rat) / 1099511627776)
def q11EdgeS002G011082E2LogUp : Rat := ((397495893231 : Rat) / 549755813888)
def q11EdgeS002G011082E2LogY : Rat := ((-304519841315 : Rat) / 1894503414237)
theorem q11EdgeS002G011082E2LogK_exact : logRed q11EdgeS002G011082E2LogArgument = q11EdgeS002G011082E2LogK := by
  have hBridge1 : q11EdgeS002G011082E2LogArgument = N3.frac (1114203086173475702847893761691251728721) (6163984432618298222817103491618025000000) := rfl
  have hInt2 : (6163984432618298222817103491618025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1828802587338355366265533790474047621681 : Int) * 1114203086173475702847893761691251728721 + (-330574729558310980768573357121319312714 : Int) * 6163984432618298222817103491618025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082E2LogArgument.num = (1114203086173475702847893761691251728721 : Int) ∧ q11EdgeS002G011082E2LogArgument.den = (6163984432618298222817103491618025000000 : Nat) := N3.canonical hInt2 (1828802587338355366265533790474047621681) (-330574729558310980768573357121319312714) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1114203086173475702847893761691251728721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1114203086173475702847893761691251728721 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1114203086173475702847893761691251728721 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6163984432618298222817103491618025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6163984432618298222817103491618025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6163984432618298222817103491618025000000 = 132 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (770498054077287277852137936452253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1114203086173475702847893761691251728721 : Int) * 8 * (770498054077287277852137936452253125000 : Int) = (1114203086173475702847893761691251728721 : Int) * 6163984432618298222817103491618025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G011082E2LogArgument / pow2z (-3 : Int)) = N3.frac (1114203086173475702847893761691251728721) (770498054077287277852137936452253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (770498054077287277852137936452253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 770498054077287277852137936452253124999 rfl
  have hInt42 : (4 : Int) * 770498054077287277852137936452253125000 < (1114203086173475702847893761691251728721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260617042211277997135129539264742686162 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G011082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (129 : Int) - 132 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G011082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1114203086173475702847893761691251728721 : Int) - (Nat.log2 6163984432618298222817103491618025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G011082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G011082E2LogDown_exact : rdn (q11EdgeS002G011082E2LogArgument / pow2z q11EdgeS002G011082E2LogK) = q11EdgeS002G011082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G011082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G011082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G011082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G011082E2LogArgument = N3.frac (1114203086173475702847893761691251728721) (6163984432618298222817103491618025000000) := rfl
  have hInt11 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1114203086173475702847893761691251728721 : Int) * 4 * (1540996108154574555704275872904506250000 : Int) = (1114203086173475702847893761691251728721 : Int) * 6163984432618298222817103491618025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082E2LogArgument / pow2z q11EdgeS002G011082E2LogK) = N3.frac (1114203086173475702847893761691251728721) (1540996108154574555704275872904506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (1540996108154574555704275872904506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (794991786461 : Int) * 1540996108154574555704275872904506250000 ≤ (1114203086173475702847893761691251728721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387473185115714633530410440360799304496 rfl
  have hInt19 : (1114203086173475702847893761691251728721 : Int) * 1099511627776 < ((794991786461 : Int)+1) * 1540996108154574555704275872904506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153522923038859922173865432543706945503 rfl
  have hBridge20 : (rdn (q11EdgeS002G011082E2LogArgument / pow2z q11EdgeS002G011082E2LogK)) = N3.frac (794991786461) 1099511627776 := root129_rdn_cert (794991786461 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G011082E2LogDown = N3.frac (794991786461) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (794991786461 : Int) * 1099511627776 = (794991786461 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G011082E2LogArgument / pow2z q11EdgeS002G011082E2LogK)) = q11EdgeS002G011082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G011082E2LogUp_exact : rup (q11EdgeS002G011082E2LogArgument / pow2z q11EdgeS002G011082E2LogK) = q11EdgeS002G011082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G011082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G011082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G011082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G011082E2LogArgument = N3.frac (1114203086173475702847893761691251728721) (6163984432618298222817103491618025000000) := rfl
  have hInt18 : (6163984432618298222817103491618025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1114203086173475702847893761691251728721 : Int) * 4 * (1540996108154574555704275872904506250000 : Int) = (1114203086173475702847893761691251728721 : Int) * 6163984432618298222817103491618025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G011082E2LogArgument / pow2z q11EdgeS002G011082E2LogK) = N3.frac (1114203086173475702847893761691251728721) (1540996108154574555704275872904506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (1540996108154574555704275872904506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((794991786462 : Int)-1) * 1540996108154574555704275872904506250000 < (1114203086173475702847893761691251728721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 387473185115714633530410440360799304495 rfl
  have hInt26 : (1114203086173475702847893761691251728721 : Int) * 1099511627776 ≤ (794991786462 : Int) * 1540996108154574555704275872904506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1153522923038859922173865432543706945504 rfl
  have hBridge27 : (rup (q11EdgeS002G011082E2LogArgument / pow2z q11EdgeS002G011082E2LogK)) = N3.frac (794991786462) 1099511627776 := root129_rup_cert (794991786462 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G011082E2LogUp = N3.frac (397495893231) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (794991786462 : Int) * 549755813888 = (397495893231 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G011082E2LogArgument / pow2z q11EdgeS002G011082E2LogK)) = q11EdgeS002G011082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G011082E2LogY_exact : logCoordinate q11EdgeS002G011082E2LogDown = q11EdgeS002G011082E2LogY := by
  have hBridge1 : q11EdgeS002G011082E2LogDown = N3.frac (794991786461) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794991786461 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304519841315 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082E2LogDown - (1 : Rat)) = N3.frac (-304519841315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794991786461 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894503414237 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082E2LogDown + (1 : Rat)) = N3.frac (1894503414237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304519841315 : Int) * 1099511627776 * (1894503414237 : Int) = (-304519841315 : Int) * 1099511627776 * (1894503414237 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082E2LogDown - (1 : Rat)) / (q11EdgeS002G011082E2LogDown + (1 : Rat))) = N3.frac (-304519841315) (1894503414237) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082E2LogDown = ((q11EdgeS002G011082E2LogDown - (1 : Rat)) / (q11EdgeS002G011082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082E2LogDown = N3.frac (-304519841315) (1894503414237) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt23 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304519841315 : Int) * 1894503414237 = (-304519841315 : Int) * 1894503414237 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082E2LogDown = q11EdgeS002G011082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082E2LogH0 : Rat := ((2202967952336651994487550918503602693282111465622650423435611169303477081333030466706483682295594421047597926098939697285388 : Rat) / 2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113)
def q11EdgeS002G011082E2LogH1 : Rat := ((206024562556321161302735241429087753783217714736126494093926759595939165343492469598960538596778419 : Rat) / 608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977)
def q11EdgeS002G011082E2LogH2 : Rat := ((172721759987576977387023914096616471673239848558038721034608430084127191008 : Rat) / 847644578254593819028253319401497030425304995975062711566759271596294818165)
def q11EdgeS002G011082E2LogH3 : Rat := ((6886151156533004052210507694758602926950580835851 : Rat) / 47233812316529100245514039290480437251209013990057)
def q11EdgeS002G011082E2LogH4 : Rat := ((1493154298366769080947292 : Rat) / 13160191684037383385737953)
def q11EdgeS002G011082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082E2LogP1 : Rat := ((92732333754512780929225 : Rat) / 3589143186555650014292169)
def q11EdgeS002G011082E2LogP2 : Rat := ((8599285723558350477059420849402676854459100625 : Rat) / 12881948813598845521503828897403755613966094724561)
def q11EdgeS002G011082E2LogP3 : Rat := ((797431833767429886656376862127889953477409245723801933953245278265625 : Rat) / 46235158813886935583359271967354383477743908871367056994550505723434262809)
def q11EdgeS002G011082E2LogP4 : Rat := ((73947714955394463300926388721066427153284376194837686174210863288944936956899640883875390625 : Rat) / 165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721)
def q11EdgeS002G011082E2LogP5 : Rat := ((6857344183627215571534103018585742327994406892421992780099896500447368814124101235968894322012125079373797353515625 : Rat) / 595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849)
def q11EdgeS002G011082E2LogP6 : Rat := ((635897529505685932019702315544282569430069551789639594590900825808947881198313072397864260767432032318921921378491085441958838008056640625 : Rat) / 2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481)
theorem q11EdgeS002G011082E2LogH6_exact : hsum (q11EdgeS002G011082E2LogY ^ 2) 6 0 = q11EdgeS002G011082E2LogH6 := by
  have hBridge1 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt2 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge6 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge8 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082E2LogH5_exact : hsum (q11EdgeS002G011082E2LogY ^ 2) 5 1 = q11EdgeS002G011082E2LogH5 := by
  have hBridge1 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt2 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge6 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge8 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92732333754512780929225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3589143186555650014292169 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH6)) = q11EdgeS002G011082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 5 0 q11EdgeS002G011082E2LogH6 q11EdgeS002G011082E2LogH5 q11EdgeS002G011082E2LogH6_exact hBridge32
theorem q11EdgeS002G011082E2LogH4_exact : hsum (q11EdgeS002G011082E2LogY ^ 2) 4 2 = q11EdgeS002G011082E2LogH4 := by
  have hBridge1 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt2 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge6 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge8 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E2LogH4 = N3.frac (1493154298366769080947292) (13160191684037383385737953) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39480575052112150157213859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92732333754512780929225 : Int) * (1 : Int) * (39480575052112150157213859 : Int) = (92732333754512780929225 : Int) * 3589143186555650014292169 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH5) = N3.frac (92732333754512780929225) (39480575052112150157213859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39480575052112150157213859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13160191684037383385737953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39480575052112150157213859 + (92732333754512780929225 : Int) * 9) * (13160191684037383385737953 : Int) = (1493154298366769080947292 : Int) * 9 * 39480575052112150157213859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH5)) = N3.frac (1493154298366769080947292) (13160191684037383385737953) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13160191684037383385737953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13160191684037383385737953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1493154298366769080947292 : Int) * 13160191684037383385737953 = (1493154298366769080947292 : Int) * 13160191684037383385737953 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH5)) = q11EdgeS002G011082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 4 1 q11EdgeS002G011082E2LogH5 q11EdgeS002G011082E2LogH4 q11EdgeS002G011082E2LogH5_exact hBridge32
theorem q11EdgeS002G011082E2LogH3_exact : hsum (q11EdgeS002G011082E2LogY ^ 2) 3 3 = q11EdgeS002G011082E2LogH3 := by
  have hBridge1 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt2 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge6 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge8 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E2LogH3 = N3.frac (6886151156533004052210507694758602926950580835851) (47233812316529100245514039290480437251209013990057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E2LogH4 = N3.frac (1493154298366769080947292) (13160191684037383385737953) := rfl
  have hInt19 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13160191684037383385737953 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47233812316529100245514039290480437251209013990057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92732333754512780929225 : Int) * (1493154298366769080947292 : Int) * (47233812316529100245514039290480437251209013990057 : Int) = (138463682743132588565644938975683319635007408700 : Int) * 3589143186555650014292169 * 13160191684037383385737953 := rfl
  have hBridge23 : ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH4) = N3.frac (138463682743132588565644938975683319635007408700) (47233812316529100245514039290480437251209013990057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47233812316529100245514039290480437251209013990057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47233812316529100245514039290480437251209013990057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47233812316529100245514039290480437251209013990057 + (138463682743132588565644938975683319635007408700 : Int) * 7) * (47233812316529100245514039290480437251209013990057 : Int) = (6886151156533004052210507694758602926950580835851 : Int) * 7 * 47233812316529100245514039290480437251209013990057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH4)) = N3.frac (6886151156533004052210507694758602926950580835851) (47233812316529100245514039290480437251209013990057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47233812316529100245514039290480437251209013990057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47233812316529100245514039290480437251209013990057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6886151156533004052210507694758602926950580835851 : Int) * 47233812316529100245514039290480437251209013990057 = (6886151156533004052210507694758602926950580835851 : Int) * 47233812316529100245514039290480437251209013990057 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH4)) = q11EdgeS002G011082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 3 2 q11EdgeS002G011082E2LogH4 q11EdgeS002G011082E2LogH3 q11EdgeS002G011082E2LogH4_exact hBridge32
theorem q11EdgeS002G011082E2LogH2_exact : hsum (q11EdgeS002G011082E2LogY ^ 2) 2 4 = q11EdgeS002G011082E2LogH2 := by
  have hBridge1 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt2 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge6 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge8 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E2LogH2 = N3.frac (172721759987576977387023914096616471673239848558038721034608430084127191008) (847644578254593819028253319401497030425304995975062711566759271596294818165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E2LogH3 = N3.frac (6886151156533004052210507694758602926950580835851) (47233812316529100245514039290480437251209013990057) := rfl
  have hInt19 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47233812316529100245514039290480437251209013990057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (169528915650918763805650663880299406085060999195012542313351854319258963633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92732333754512780929225 : Int) * (6886151156533004052210507694758602926950580835851 : Int) * (169528915650918763805650663880299406085060999195012542313351854319258963633 : Int) = (638568867331642716274650043263413117635769872605235744251315152973645475 : Int) * 3589143186555650014292169 * 47233812316529100245514039290480437251209013990057 := rfl
  have hBridge23 : ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH3) = N3.frac (638568867331642716274650043263413117635769872605235744251315152973645475) (169528915650918763805650663880299406085060999195012542313351854319258963633) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (169528915650918763805650663880299406085060999195012542313351854319258963633 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (847644578254593819028253319401497030425304995975062711566759271596294818165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 169528915650918763805650663880299406085060999195012542313351854319258963633 + (638568867331642716274650043263413117635769872605235744251315152973645475 : Int) * 5) * (847644578254593819028253319401497030425304995975062711566759271596294818165 : Int) = (172721759987576977387023914096616471673239848558038721034608430084127191008 : Int) * 5 * 169528915650918763805650663880299406085060999195012542313351854319258963633 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH3)) = N3.frac (172721759987576977387023914096616471673239848558038721034608430084127191008) (847644578254593819028253319401497030425304995975062711566759271596294818165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (847644578254593819028253319401497030425304995975062711566759271596294818165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (847644578254593819028253319401497030425304995975062711566759271596294818165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172721759987576977387023914096616471673239848558038721034608430084127191008 : Int) * 847644578254593819028253319401497030425304995975062711566759271596294818165 = (172721759987576977387023914096616471673239848558038721034608430084127191008 : Int) * 847644578254593819028253319401497030425304995975062711566759271596294818165 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH3)) = q11EdgeS002G011082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 2 3 q11EdgeS002G011082E2LogH3 q11EdgeS002G011082E2LogH2 q11EdgeS002G011082E2LogH3_exact hBridge32
theorem q11EdgeS002G011082E2LogH1_exact : hsum (q11EdgeS002G011082E2LogY ^ 2) 1 5 = q11EdgeS002G011082E2LogH1 := by
  have hBridge1 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt2 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge6 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge8 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E2LogH1 = N3.frac (206024562556321161302735241429087753783217714736126494093926759595939165343492469598960538596778419) (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E2LogH2 = N3.frac (172721759987576977387023914096616471673239848558038721034608430084127191008) (847644578254593819028253319401497030425304995975062711566759271596294818165) := rfl
  have hInt19 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (847644578254593819028253319401497030425304995975062711566759271596294818165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92732333754512780929225 : Int) * (172721759987576977387023914096616471673239848558038721034608430084127191008 : Int) * (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 : Int) = (3203378378766967917080763915541519797692904807549901427749299698995782807700584173992034260881760 : Int) * 3589143186555650014292169 * 847644578254593819028253319401497030425304995975062711566759271596294818165 := rfl
  have hBridge23 : ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH2) = N3.frac (3203378378766967917080763915541519797692904807549901427749299698995782807700584173992034260881760) (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 + (3203378378766967917080763915541519797692904807549901427749299698995782807700584173992034260881760 : Int) * 3) * (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 : Int) = (206024562556321161302735241429087753783217714736126494093926759595939165343492469598960538596778419 : Int) * 3 * 608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH2)) = N3.frac (206024562556321161302735241429087753783217714736126494093926759595939165343492469598960538596778419) (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206024562556321161302735241429087753783217714736126494093926759595939165343492469598960538596778419 : Int) * 608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 = (206024562556321161302735241429087753783217714736126494093926759595939165343492469598960538596778419 : Int) * 608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH2)) = q11EdgeS002G011082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 1 4 q11EdgeS002G011082E2LogH2 q11EdgeS002G011082E2LogH1 q11EdgeS002G011082E2LogH2_exact hBridge32
theorem q11EdgeS002G011082E2LogH0_exact : hsum (q11EdgeS002G011082E2LogY ^ 2) 0 6 = q11EdgeS002G011082E2LogH0 := by
  have hBridge1 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt2 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge6 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge8 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082E2LogH0 = N3.frac (2202967952336651994487550918503602693282111465622650423435611169303477081333030466706483682295594421047597926098939697285388) (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082E2LogH1 = N3.frac (206024562556321161302735241429087753783217714736126494093926759595939165343492469598960538596778419) (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977) := rfl
  have hInt19 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92732333754512780929225 : Int) * (206024562556321161302735241429087753783217714736126494093926759595939165343492469598960538596778419 : Int) * (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 : Int) = (19105138496600270818968918347790281196213683622284672480452798014600978101927632613577914181499800227968217441286246395275 : Int) * 3589143186555650014292169 * 608463552532662580156963432540638701956574429785729777998532379690830147607375656274905513007689977 := rfl
  have hBridge23 : ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH1) = N3.frac (19105138496600270818968918347790281196213683622284672480452798014600978101927632613577914181499800227968217441286246395275) (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 + (19105138496600270818968918347790281196213683622284672480452798014600978101927632613577914181499800227968217441286246395275 : Int) * 1) * (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 : Int) = (2202967952336651994487550918503602693282111465622650423435611169303477081333030466706483682295594421047597926098939697285388 : Int) * 1 * 2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH1)) = N3.frac (2202967952336651994487550918503602693282111465622650423435611169303477081333030466706483682295594421047597926098939697285388) (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2202967952336651994487550918503602693282111465622650423435611169303477081333030466706483682295594421047597926098939697285388 : Int) * 2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 = (2202967952336651994487550918503602693282111465622650423435611169303477081333030466706483682295594421047597926098939697285388 : Int) * 2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082E2LogY ^ 2) * q11EdgeS002G011082E2LogH1)) = q11EdgeS002G011082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 0 5 q11EdgeS002G011082E2LogH1 q11EdgeS002G011082E2LogH0 q11EdgeS002G011082E2LogH1_exact hBridge32
theorem q11EdgeS002G011082E2LogP0_exact : (q11EdgeS002G011082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082E2LogP0 := by
  have hBridge1 : q11EdgeS002G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082E2LogP1_exact : (q11EdgeS002G011082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082E2LogP1 := by
  have hBridge1 : q11EdgeS002G011082E2LogP1 = N3.frac (92732333754512780929225) (3589143186555650014292169) := rfl
  have hBridge2 : q11EdgeS002G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt4 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge8 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge10 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92732333754512780929225 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1 * 3589143186555650014292169 := rfl
  have hBridge15 : (q11EdgeS002G011082E2LogP0 * (q11EdgeS002G011082E2LogY ^ 2)) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92732333754512780929225 : Int) * 3589143186555650014292169 = (92732333754512780929225 : Int) * 3589143186555650014292169 := rfl
  have hBridge19 : (q11EdgeS002G011082E2LogP0 * (q11EdgeS002G011082E2LogY ^ 2)) = q11EdgeS002G011082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 0 q11EdgeS002G011082E2LogP0 q11EdgeS002G011082E2LogP1 q11EdgeS002G011082E2LogP0_exact hBridge19
theorem q11EdgeS002G011082E2LogP2_exact : (q11EdgeS002G011082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082E2LogP2 := by
  have hBridge1 : q11EdgeS002G011082E2LogP2 = N3.frac (8599285723558350477059420849402676854459100625) (12881948813598845521503828897403755613966094724561) := rfl
  have hBridge2 : q11EdgeS002G011082E2LogP1 = N3.frac (92732333754512780929225) (3589143186555650014292169) := rfl
  have hBridge3 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt4 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge8 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge10 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge9.trans hBridge8
  have hInt11 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12881948813598845521503828897403755613966094724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92732333754512780929225 : Int) * (92732333754512780929225 : Int) * (12881948813598845521503828897403755613966094724561 : Int) = (8599285723558350477059420849402676854459100625 : Int) * 3589143186555650014292169 * 3589143186555650014292169 := rfl
  have hBridge15 : (q11EdgeS002G011082E2LogP1 * (q11EdgeS002G011082E2LogY ^ 2)) = N3.frac (8599285723558350477059420849402676854459100625) (12881948813598845521503828897403755613966094724561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12881948813598845521503828897403755613966094724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12881948813598845521503828897403755613966094724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8599285723558350477059420849402676854459100625 : Int) * 12881948813598845521503828897403755613966094724561 = (8599285723558350477059420849402676854459100625 : Int) * 12881948813598845521503828897403755613966094724561 := rfl
  have hBridge19 : (q11EdgeS002G011082E2LogP1 * (q11EdgeS002G011082E2LogY ^ 2)) = q11EdgeS002G011082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 1 q11EdgeS002G011082E2LogP1 q11EdgeS002G011082E2LogP2 q11EdgeS002G011082E2LogP1_exact hBridge19
theorem q11EdgeS002G011082E2LogP3_exact : (q11EdgeS002G011082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082E2LogP3 := by
  have hBridge1 : q11EdgeS002G011082E2LogP3 = N3.frac (797431833767429886656376862127889953477409245723801933953245278265625) (46235158813886935583359271967354383477743908871367056994550505723434262809) := rfl
  have hBridge2 : q11EdgeS002G011082E2LogP2 = N3.frac (8599285723558350477059420849402676854459100625) (12881948813598845521503828897403755613966094724561) := rfl
  have hBridge3 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt4 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge8 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge10 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge9.trans hBridge8
  have hInt11 : (12881948813598845521503828897403755613966094724561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46235158813886935583359271967354383477743908871367056994550505723434262809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8599285723558350477059420849402676854459100625 : Int) * (92732333754512780929225 : Int) * (46235158813886935583359271967354383477743908871367056994550505723434262809 : Int) = (797431833767429886656376862127889953477409245723801933953245278265625 : Int) * 12881948813598845521503828897403755613966094724561 * 3589143186555650014292169 := rfl
  have hBridge15 : (q11EdgeS002G011082E2LogP2 * (q11EdgeS002G011082E2LogY ^ 2)) = N3.frac (797431833767429886656376862127889953477409245723801933953245278265625) (46235158813886935583359271967354383477743908871367056994550505723434262809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46235158813886935583359271967354383477743908871367056994550505723434262809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46235158813886935583359271967354383477743908871367056994550505723434262809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (797431833767429886656376862127889953477409245723801933953245278265625 : Int) * 46235158813886935583359271967354383477743908871367056994550505723434262809 = (797431833767429886656376862127889953477409245723801933953245278265625 : Int) * 46235158813886935583359271967354383477743908871367056994550505723434262809 := rfl
  have hBridge19 : (q11EdgeS002G011082E2LogP2 * (q11EdgeS002G011082E2LogY ^ 2)) = q11EdgeS002G011082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 2 q11EdgeS002G011082E2LogP2 q11EdgeS002G011082E2LogP3 q11EdgeS002G011082E2LogP2_exact hBridge19
theorem q11EdgeS002G011082E2LogP4_exact : (q11EdgeS002G011082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082E2LogP4 := by
  have hBridge1 : q11EdgeS002G011082E2LogP4 = N3.frac (73947714955394463300926388721066427153284376194837686174210863288944936956899640883875390625) (165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721) := rfl
  have hBridge2 : q11EdgeS002G011082E2LogP3 = N3.frac (797431833767429886656376862127889953477409245723801933953245278265625) (46235158813886935583359271967354383477743908871367056994550505723434262809) := rfl
  have hBridge3 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt4 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge8 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge10 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge9.trans hBridge8
  have hInt11 : (46235158813886935583359271967354383477743908871367056994550505723434262809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (797431833767429886656376862127889953477409245723801933953245278265625 : Int) * (92732333754512780929225 : Int) * (165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721 : Int) = (73947714955394463300926388721066427153284376194837686174210863288944936956899640883875390625 : Int) * 46235158813886935583359271967354383477743908871367056994550505723434262809 * 3589143186555650014292169 := rfl
  have hBridge15 : (q11EdgeS002G011082E2LogP3 * (q11EdgeS002G011082E2LogY ^ 2)) = N3.frac (73947714955394463300926388721066427153284376194837686174210863288944936956899640883875390625) (165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73947714955394463300926388721066427153284376194837686174210863288944936956899640883875390625 : Int) * 165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721 = (73947714955394463300926388721066427153284376194837686174210863288944936956899640883875390625 : Int) * 165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721 := rfl
  have hBridge19 : (q11EdgeS002G011082E2LogP3 * (q11EdgeS002G011082E2LogY ^ 2)) = q11EdgeS002G011082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 3 q11EdgeS002G011082E2LogP3 q11EdgeS002G011082E2LogP4 q11EdgeS002G011082E2LogP3_exact hBridge19
theorem q11EdgeS002G011082E2LogP5_exact : (q11EdgeS002G011082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082E2LogP5 := by
  have hBridge1 : q11EdgeS002G011082E2LogP5 = N3.frac (6857344183627215571534103018585742327994406892421992780099896500447368814124101235968894322012125079373797353515625) (595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849) := rfl
  have hBridge2 : q11EdgeS002G011082E2LogP4 = N3.frac (73947714955394463300926388721066427153284376194837686174210863288944936956899640883875390625) (165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721) := rfl
  have hBridge3 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt4 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge8 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge10 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge9.trans hBridge8
  have hInt11 : (165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73947714955394463300926388721066427153284376194837686174210863288944936956899640883875390625 : Int) * (92732333754512780929225 : Int) * (595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849 : Int) = (6857344183627215571534103018585742327994406892421992780099896500447368814124101235968894322012125079373797353515625 : Int) * 165944605236180703679171845238356009624520299032471757635963376279317312983829724438610594456642721 * 3589143186555650014292169 := rfl
  have hBridge15 : (q11EdgeS002G011082E2LogP4 * (q11EdgeS002G011082E2LogY ^ 2)) = N3.frac (6857344183627215571534103018585742327994406892421992780099896500447368814124101235968894322012125079373797353515625) (595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6857344183627215571534103018585742327994406892421992780099896500447368814124101235968894322012125079373797353515625 : Int) * 595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849 = (6857344183627215571534103018585742327994406892421992780099896500447368814124101235968894322012125079373797353515625 : Int) * 595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849 := rfl
  have hBridge19 : (q11EdgeS002G011082E2LogP4 * (q11EdgeS002G011082E2LogY ^ 2)) = q11EdgeS002G011082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 4 q11EdgeS002G011082E2LogP4 q11EdgeS002G011082E2LogP5 q11EdgeS002G011082E2LogP4_exact hBridge19
theorem q11EdgeS002G011082E2LogP6_exact : (q11EdgeS002G011082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082E2LogP6 := by
  have hBridge1 : q11EdgeS002G011082E2LogP6 = N3.frac (635897529505685932019702315544282569430069551789639594590900825808947881198313072397864260767432032318921921378491085441958838008056640625) (2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481) := rfl
  have hBridge2 : q11EdgeS002G011082E2LogP5 = N3.frac (6857344183627215571534103018585742327994406892421992780099896500447368814124101235968894322012125079373797353515625) (595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849) := rfl
  have hBridge3 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hInt4 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge8 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge10 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge9.trans hBridge8
  have hInt11 : (595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6857344183627215571534103018585742327994406892421992780099896500447368814124101235968894322012125079373797353515625 : Int) * (92732333754512780929225 : Int) * (2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481 : Int) = (635897529505685932019702315544282569430069551789639594590900825808947881198313072397864260767432032318921921378491085441958838008056640625 : Int) * 595598949229105015545976909133403385114335758727372477533225010351511664517573500207156118576571260223535375088450941151849 * 3589143186555650014292169 := rfl
  have hBridge15 : (q11EdgeS002G011082E2LogP5 * (q11EdgeS002G011082E2LogY ^ 2)) = N3.frac (635897529505685932019702315544282569430069551789639594590900825808947881198313072397864260767432032318921921378491085441958838008056640625) (2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (635897529505685932019702315544282569430069551789639594590900825808947881198313072397864260767432032318921921378491085441958838008056640625 : Int) * 2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481 = (635897529505685932019702315544282569430069551789639594590900825808947881198313072397864260767432032318921921378491085441958838008056640625 : Int) * 2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481 := rfl
  have hBridge19 : (q11EdgeS002G011082E2LogP5 * (q11EdgeS002G011082E2LogY ^ 2)) = q11EdgeS002G011082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2LogY ^ 2) 5 q11EdgeS002G011082E2LogP5 q11EdgeS002G011082E2LogP6 q11EdgeS002G011082E2LogP5_exact hBridge19
def q11EdgeS002G011082E2LogPositive : QI := ⟨((-940403479109 : Rat) / 549755813888), ((-117550434875 : Rat) / 68719476736)⟩
theorem q11EdgeS002G011082E2LogPositive_exact : logPos q11EdgeS002G011082E2LogArgument q11EdgeS002G011082E2LogK = q11EdgeS002G011082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082E2LogArgument q11EdgeS002G011082E2LogK q11EdgeS002G011082E2LogDown q11EdgeS002G011082E2LogUp q11EdgeS002G011082E2LogY q11EdgeS002G011082E2LogH0 q11EdgeS002G011082E2LogP6 q11EdgeS002G011082E2LogPositive
    q11EdgeS002G011082E2LogDown_exact q11EdgeS002G011082E2LogUp_exact q11EdgeS002G011082E2LogY_exact q11EdgeS002G011082E2LogH0_exact q11EdgeS002G011082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E2LogDown = N3.frac (794991786461) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082E2LogUp = N3.frac (397495893231) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G011082E2LogY = N3.frac (-304519841315) (1894503414237) := rfl
  have hBridge7 : q11EdgeS002G011082E2LogH0 = N3.frac (2202967952336651994487550918503602693282111465622650423435611169303477081333030466706483682295594421047597926098939697285388) (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113) := rfl
  have hBridge8 : q11EdgeS002G011082E2LogP6 = N3.frac (635897529505685932019702315544282569430069551789639594590900825808947881198313072397864260767432032318921921378491085441958838008056640625) (2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794991786461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794991786460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894503414237 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894503414236 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304519841315 : Int) * 1 < (0 : Int) * 1894503414237 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304519841314 rfl
  have hBridge16 : q11EdgeS002G011082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G011082E2LogY) = N3.frac (304519841315) (1894503414237) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304519841315) (1894503414237))
  have hInt18 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304519841315 : Int) * (2202967952336651994487550918503602693282111465622650423435611169303477081333030466706483682295594421047597926098939697285388 : Int) * (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 : Int) = (-670847451267587748819727260445699589414075200039551584614329870396336439885273786389518801614291288021013816517572213607100490028205220 : Int) * 1894503414237 * 2183862813840051723668582000155812412085897782000365750955158371288876103231102834092905768114094620819629708657653450890113 := rfl
  have hBridge22 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0) = N3.frac (-670847451267587748819727260445699589414075200039551584614329870396336439885273786389518801614291288021013816517572213607100490028205220) (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-670847451267587748819727260445699589414075200039551584614329870396336439885273786389518801614291288021013816517572213607100490028205220 : Int) * (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 : Int) = (-1341694902535175497639454520891399178828150400079103169228659740792672879770547572779037603228582576042027633035144427214200980056410440 : Int) * 1 * 4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) = N3.frac (-1341694902535175497639454520891399178828150400079103169228659740792672879770547572779037603228582576042027633035144427214200980056410440) (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4049860834108146593046703769237791853101226932184405691407202384364133818072255780221293638687363708834271357725123919520857996835577639036607507100425617337997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304519841315 : Int) * (635897529505685932019702315544282569430069551789639594590900825808947881198313072397864260767432032318921921378491085441958838008056640625 : Int) * (4049860834108146593046703769237791853101226932184405691407202384364133818072255780221293638687363708834271357725123919520857996835577639036607507100425617337997 : Int) = (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875 : Int) * 1894503414237 * 2137689910545346784076820133622406595163156865723514348985348138124076407358139324882427801573878990044016905152271165556088953344469696001280570481 := rfl
  have hBridge32 : ((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) = N3.frac (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875) (4049860834108146593046703769237791853101226932184405691407202384364133818072255780221293638687363708834271357725123919520857996835577639036607507100425617337997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894503414237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304519841315 : Int) * (-304519841315 : Int) * (3589143186555650014292169 : Int) = (92732333754512780929225 : Int) * 1894503414237 * 1894503414237 := rfl
  have hBridge37 : (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) = N3.frac (92732333754512780929225) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G011082E2LogY ^ 2) = (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogY) := pow_two q11EdgeS002G011082E2LogY
  have hBridge39 : (q11EdgeS002G011082E2LogY ^ 2) = N3.frac (92732333754512780929225) (3589143186555650014292169) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3589143186555650014292169 - (92732333754512780929225 : Int) * 1) * (3589143186555650014292169 : Int) = (3496410852801137233362944 : Int) * 1 * 3589143186555650014292169 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2)) = N3.frac (3496410852801137233362944) (3589143186555650014292169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4049860834108146593046703769237791853101226932184405691407202384364133818072255780221293638687363708834271357725123919520857996835577639036607507100425617337997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3589143186555650014292169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3945224984545329720548305089300433780062616484177302046733419857597716909529979161496013273804449746448619706795978850079707842925486909049466454152965701763072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3496410852801137233362944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875 : Int) * 3589143186555650014292169 * (3945224984545329720548305089300433780062616484177302046733419857597716909529979161496013273804449746448619706795978850079707842925486909049466454152965701763072 : Int) = (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875 : Int) * 4049860834108146593046703769237791853101226932184405691407202384364133818072255780221293638687363708834271357725123919520857996835577639036607507100425617337997 * (3496410852801137233362944 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))) = N3.frac (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875) (3945224984545329720548305089300433780062616484177302046733419857597716909529979161496013273804449746448619706795978850079707842925486909049466454152965701763072) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3945224984545329720548305089300433780062616484177302046733419857597716909529979161496013273804449746448619706795978850079707842925486909049466454152965701763072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875 : Int) * (1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536 : Int) = (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875 : Int) * 1 * 3945224984545329720548305089300433780062616484177302046733419857597716909529979161496013273804449746448619706795978850079707842925486909049466454152965701763072 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2)))) = N3.frac (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875) (1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G011082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G011082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G011082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G011082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397495893231 : Int) * 1099511627776 - (794991786461 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G011082E2LogUp - q11EdgeS002G011082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794991786461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794991786461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794991786461 : Int) = (1 : Int) * 1099511627776 * (794991786461 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G011082E2LogUp - q11EdgeS002G011082E2LogDown) / q11EdgeS002G011082E2LogDown) = N3.frac (1) (794991786461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1341694902535175497639454520891399178828150400079103169228659740792672879770547572779037603228582576042027633035144427214200980056410440 : Int) * 1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536 - (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875 : Int) * 4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781) * (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) = (-7036674929688005058412318816886263139359159017651991584264083909734529222908925411159764802981653462911401247984570789896636791216698579484537214320486332743665 : Int) * 4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 * 1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) = N3.frac (-7036674929688005058412318816886263139359159017651991584264083909734529222908925411159764802981653462911401247984570789896636791216698579484537214320486332743665) (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G011082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7036674929688005058412318816886263139359159017651991584264083909734529222908925411159764802981653462911401247984570789896636791216698579484537214320486332743665 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896) * (10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 : Int) = (-17699009061585781663754687266449317591352215245674949201632098011646014708299921717050188371946214960218563127292475800448754636720633056037004997823056956777016561051975942053 : Int) * 21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) + ((q11EdgeS002G011082E2LogK : Rat) * L2.hi)) = N3.frac (-17699009061585781663754687266449317591352215245674949201632098011646014708299921717050188371946214960218563127292475800448754636720633056037004997823056956777016561051975942053) (10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1341694902535175497639454520891399178828150400079103169228659740792672879770547572779037603228582576042027633035144427214200980056410440 : Int) * 1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536 + (193643414777672010408867626583082985898365249900394223605862051818243265289615768852287731233808182601806054970053011392927411992975198894656982421875 : Int) * 4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781) * (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) = (-7036674925427849933303534587891175354531333327887956086455410990405564082907573574788217888231323375767621230744837580555470540572295515639082838638032719462415 : Int) * 4137335557045199927306805462343589080677235750919078438767307978293827891789804386639856942552463267704864386402002060892064285206738781 * 1972612492272664860274152544650216890031308242088651023366709928798858454764989580748006636902224873224309853397989425039853921462743454524733227076482850881536 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) = N3.frac (-7036674925427849933303534587891175354531333327887956086455410990405564082907573574788217888231323375767621230744837580555470540572295515639082838638032719462415) (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794991786461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7036674925427849933303534587891175354531333327887956086455410990405564082907573574788217888231323375767621230744837580555470540572295515639082838638032719462415 : Int) * 794991786461 + (1 : Int) * 21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896) * (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) = (-7036674925400555641985640839029892579257349520476595165241644164671986877678929424505123098988153289523707430298321839597193360217035074001871866995342303576079 : Int) * 21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 * 794991786461 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) + ((q11EdgeS002G011082E2LogUp - q11EdgeS002G011082E2LogDown) / q11EdgeS002G011082E2LogDown)) = N3.frac (-7036674925400555641985640839029892579257349520476595165241644164671986877678929424505123098988153289523707430298321839597193360217035074001871866995342303576079) (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G011082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7036674925400555641985640839029892579257349520476595165241644164671986877678929424505123098988153289523707430298321839597193360217035074001871866995342303576079 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896) * (10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 : Int) = (-17699009059541366468065449932824301766544170405263905466794027844872937378786341583093175914099416090053620403208528667617954462115063563299453244970939234662868358634753622107 : Int) * 21698737414999313463015677991152385790344390662975161257033809216787443002414885388228073005924473605467408387377883675438393136090177999772065497841311359696896 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) + ((q11EdgeS002G011082E2LogUp - q11EdgeS002G011082E2LogDown) / q11EdgeS002G011082E2LogDown)) + ((q11EdgeS002G011082E2LogK : Rat) * L2.lo)) = N3.frac (-17699009059541366468065449932824301766544170405263905466794027844872937378786341583093175914099416090053620403208528667617954462115063563299453244970939234662868358634753622107) (10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1880806958218 : Int) * 10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 ≤ (-17699009061585781663754687266449317591352215245674949201632098011646014708299921717050188371946214960218563127292475800448754636720633056037004997823056956777016561051975942053 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4086869673539051401106802711211782830723969990427292708850928890925474598000327356382879908163203151997594513165472241665473452135271600361587843947123156832249012114918735872 rfl
  have hInt115 : (-17699009061585781663754687266449317591352215245674949201632098011646014708299921717050188371946214960218563127292475800448754636720633056037004997823056956777016561051975942053 : Int) * 1099511627776 < ((-1880806958218 : Int)+1) * 10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6259894612025043839970466838707529546416261458211223362961609836256648110518123088901044674282167334007906465007728210871296956538099714532165922037083691167750987885081264127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) + ((q11EdgeS002G011082E2LogK : Rat) * L2.hi))) = N3.frac (-1880806958218) 1099511627776 := root129_rdn_cert (-1880806958218 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1880806958000 : Int)-1) * 10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 < (-17699009059541366468065449932824301766544170405263905466794027844872937378786341583093175914099416090053620403208528667617954462115063563299453244970939234662868358634753622107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6697299368393303025370438707173622211638587454802353968700068878604466233987480266815655283451663856152232739502164810341026485365834407891027875878559260296699912420451155967 rfl
  have hInt119 : (-17699009059541366468065449932824301766544170405263905466794027844872937378786341583093175914099416090053620403208528667617954462115063563299453244970939234662868358634753622107 : Int) * 1099511627776 ≤ (-1880806958000 : Int) * 10346764285564095241077269549919312377140231448638516071812538727182122708518450445283924582445370486005500978173200452536770408673371314893753765984206848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3649464917170792215706830842745690165501643993836162103112469848577656474530970178468269298993706629853268238671035642195743923307536907002725890105647587703300087579548844032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) + ((q11EdgeS002G011082E2LogUp - q11EdgeS002G011082E2LogDown) / q11EdgeS002G011082E2LogDown)) + ((q11EdgeS002G011082E2LogK : Rat) * L2.lo))) = N3.frac (-1880806958000) 1099511627776 := root129_rup_cert (-1880806958000 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G011082E2LogPositive.lo = N3.frac (-940403479109) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G011082E2LogPositive.hi = N3.frac (-117550434875) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1880806958218 : Int) * 549755813888 = (-940403479109 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) + ((q11EdgeS002G011082E2LogK : Rat) * L2.hi))) = q11EdgeS002G011082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1880806958000 : Int) * 68719476736 = (-117550434875 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G011082E2LogY * q11EdgeS002G011082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G011082E2LogY) * q11EdgeS002G011082E2LogP6) / ((1 : Rat) - (q11EdgeS002G011082E2LogY ^ 2))))) + ((q11EdgeS002G011082E2LogUp - q11EdgeS002G011082E2LogDown) / q11EdgeS002G011082E2LogDown)) + ((q11EdgeS002G011082E2LogK : Rat) * L2.lo))) = q11EdgeS002G011082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G011082E2LogValue : QI := ⟨((-940403479109 : Rat) / 549755813888), ((-117550434875 : Rat) / 68719476736)⟩
theorem q11EdgeS002G011082E2LogValue_exact : logI q11EdgeS002G011082E2LogArgument = q11EdgeS002G011082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082E2LogArgument q11EdgeS002G011082E2LogK q11EdgeS002G011082E2LogPositive q11EdgeS002G011082E2LogValue q11EdgeS002G011082E2LogK_exact q11EdgeS002G011082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E2LogArgument = N3.frac (1114203086173475702847893761691251728721) (6163984432618298222817103491618025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6163984432618298222817103491618025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6163984432618298222817103491618024999999 rfl
  have hInt7 : (0 : Int) * 6163984432618298222817103491618025000000 < (1114203086173475702847893761691251728721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114203086173475702847893761691251728720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082E2LogPositive.lo = N3.frac (-940403479109) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G011082E2LogPositive.hi = N3.frac (-117550434875) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G011082E2LogValue.lo = N3.frac (-940403479109) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G011082E2LogValue.hi = N3.frac (-117550434875) (68719476736) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-940403479109 : Int) * 549755813888 = (-940403479109 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G011082E2LogPositive.lo = q11EdgeS002G011082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-117550434875 : Int) * 68719476736 = (-117550434875 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G011082E2LogPositive.hi = q11EdgeS002G011082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082E2AtanMagnitude : Rat := ((30919922677488487561 : Rat) / 12576226293750000000)
def q11EdgeS002G011082E2AtanReduced : Rat := ((12576226293750000000 : Rat) / 30919922677488487561)
def q11EdgeS002G011082E2AtanRatio : Rat := ((-5767470089988487561 : Rat) / 74416071648726975122)
def q11EdgeS002G011082E2AtanDown : Rat := ((-85215468733 : Rat) / 1099511627776)
def q11EdgeS002G011082E2AtanUp : Rat := ((-21303867183 : Rat) / 274877906944)
def q11EdgeS002G011082E2AtanIndex : Nat := 2
theorem q11EdgeS002G011082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082E2AtanArgument = q11EdgeS002G011082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082E2AtanArgument = N3.frac (30919922677488487561) (12576226293750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (0 : Int) * 12576226293750000000 ≤ (30919922677488487561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30919922677488487561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082E2AtanMagnitude = N3.frac (30919922677488487561) (12576226293750000000) := rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30919922677488487561 : Int) * 12576226293750000000 = (30919922677488487561 : Int) * 12576226293750000000 := rfl
  have hBridge11 : q11EdgeS002G011082E2AtanArgument = q11EdgeS002G011082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082E2AtanMagnitude = q11EdgeS002G011082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G011082E2AtanMagnitude = N3.frac (30919922677488487561) (12576226293750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt5 : (1 : Int) * 12576226293750000000 < (30919922677488487561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18343696383738487560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12576226293750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12576226293750000000 * (30919922677488487561 : Int) = (12576226293750000000 : Int) * 1 * (30919922677488487561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082E2AtanMagnitude) = N3.frac (12576226293750000000) (30919922677488487561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082E2AtanReduced = N3.frac (12576226293750000000) (30919922677488487561) := rfl
  have hInt14 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12576226293750000000 : Int) * 30919922677488487561 = (12576226293750000000 : Int) * 30919922677488487561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082E2AtanMagnitude) = q11EdgeS002G011082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082E2AtanIndex_exact : atIdx q11EdgeS002G011082E2AtanReduced = q11EdgeS002G011082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G011082E2AtanReduced = N3.frac (12576226293750000000) (30919922677488487561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (30919922677488487561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30919922677488487560 rfl
  have hInt12 : (1 : Int) * 30919922677488487561 ≤ (12576226293750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69689887672511512439 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G011082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (30919922677488487561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30919922677488487560 rfl
  have hInt24 : (3 : Int) * 30919922677488487561 ≤ (12576226293750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7850042317534537317 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G011082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (30919922677488487561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30919922677488487560 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (12576226293750000000 : Int) * 8 < (5 : Int) * 30919922677488487561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53989803037442437804 rfl
  have hBridge37 : q11EdgeS002G011082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G011082E2AtanIndex]
theorem q11EdgeS002G011082E2AtanRatio_exact : (q11EdgeS002G011082E2AtanReduced - (q11EdgeS002G011082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082E2AtanReduced * ((q11EdgeS002G011082E2AtanIndex : Rat) / 4)) = q11EdgeS002G011082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G011082E2AtanReduced = N3.frac (12576226293750000000) (30919922677488487561) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G011082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G011082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G011082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61839845354976975122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12576226293750000000 : Int) * 2 - (1 : Int) * 30919922677488487561) * (61839845354976975122 : Int) = (-5767470089988487561 : Int) * 30919922677488487561 * 2 := rfl
  have hBridge16 : (q11EdgeS002G011082E2AtanReduced - ((q11EdgeS002G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5767470089988487561) (61839845354976975122) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12576226293750000000 : Int) * (1 : Int) * (30919922677488487561 : Int) = (6288113146875000000 : Int) * 30919922677488487561 * 2 := rfl
  have hBridge22 : (q11EdgeS002G011082E2AtanReduced * ((q11EdgeS002G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6288113146875000000) (30919922677488487561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 30919922677488487561 + (6288113146875000000 : Int) * 1) * (30919922677488487561 : Int) = (37208035824363487561 : Int) * 1 * 30919922677488487561 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082E2AtanReduced * ((q11EdgeS002G011082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37208035824363487561) (30919922677488487561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (61839845354976975122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30919922677488487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (74416071648726975122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37208035824363487561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5767470089988487561 : Int) * 30919922677488487561 * (74416071648726975122 : Int) = (-5767470089988487561 : Int) * 61839845354976975122 * (37208035824363487561 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082E2AtanReduced - ((q11EdgeS002G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082E2AtanReduced * ((q11EdgeS002G011082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5767470089988487561) (74416071648726975122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082E2AtanRatio = N3.frac (-5767470089988487561) (74416071648726975122) := rfl
  have hInt35 : (74416071648726975122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (74416071648726975122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5767470089988487561 : Int) * 74416071648726975122 = (-5767470089988487561 : Int) * 74416071648726975122 := rfl
  have hBridge38 : ((q11EdgeS002G011082E2AtanReduced - ((q11EdgeS002G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082E2AtanReduced * ((q11EdgeS002G011082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082E2AtanDown_exact : rdn q11EdgeS002G011082E2AtanRatio = q11EdgeS002G011082E2AtanDown := by
  have hBridge1 : q11EdgeS002G011082E2AtanRatio = N3.frac (-5767470089988487561) (74416071648726975122) := rfl
  have hInt2 : 0 < (74416071648726975122 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-85215468733 : Int) * 74416071648726975122 ≤ (-5767470089988487561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22146148467021766090 rfl
  have hInt4 : (-5767470089988487561 : Int) * 1099511627776 < ((-85215468733 : Int)+1) * 74416071648726975122 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52269923181705209031 rfl
  have hBridge5 : (rdn q11EdgeS002G011082E2AtanRatio) = N3.frac (-85215468733) 1099511627776 := root129_rdn_cert (-85215468733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85215468733 : Int) * 1099511627776 = (-85215468733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082E2AtanRatio) = q11EdgeS002G011082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082E2AtanUp_exact : rup q11EdgeS002G011082E2AtanRatio = q11EdgeS002G011082E2AtanUp := by
  have hBridge1 : q11EdgeS002G011082E2AtanRatio = N3.frac (-5767470089988487561) (74416071648726975122) := rfl
  have hInt2 : 0 < (74416071648726975122 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-85215468732 : Int)-1) * 74416071648726975122 < (-5767470089988487561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22146148467021766089 rfl
  have hInt4 : (-5767470089988487561 : Int) * 1099511627776 ≤ (-85215468732 : Int) * 74416071648726975122 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52269923181705209032 rfl
  have hBridge5 : (rup q11EdgeS002G011082E2AtanRatio) = N3.frac (-85215468732) 1099511627776 := root129_rup_cert (-85215468732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082E2AtanUp = N3.frac (-21303867183) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85215468732 : Int) * 274877906944 = (-21303867183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082E2AtanRatio) = q11EdgeS002G011082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082E2AtanH0 : Rat := ((8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G011082E2AtanH1 : Rat := ((2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G011082E2AtanH2 : Rat := ((1219196027631692791309518154821078134655463535533998082201121663108423506813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G011082E2AtanH3 : Rat := ((144016014471631667120445319614465858817593804231919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G011082E2AtanH4 : Rat := ((13232828930758456816140335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G011082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082E2AtanP1 : Rat := ((7261676111384900625289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082E2AtanP2 : Rat := ((52731939946658131672688336033505863186333521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082E2AtanP3 : Rat := ((382922268617630525709624073109584258301545827919484289152201012569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082E2AtanP4 : Rat := ((2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082E2AtanP5 : Rat := ((20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082E2AtanP6 : Rat := ((146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082E2AtanH6_exact : hsum (-q11EdgeS002G011082E2AtanDown ^ 2) 6 0 = q11EdgeS002G011082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge8 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (-7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082E2AtanH5_exact : hsum (-q11EdgeS002G011082E2AtanDown ^ 2) 5 1 = q11EdgeS002G011082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge8 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (-7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7261676111384900625289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH6)) = q11EdgeS002G011082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E2AtanDown ^ 2) 5 0 q11EdgeS002G011082E2AtanH6 q11EdgeS002G011082E2AtanH5 q11EdgeS002G011082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_00a4859ad978e1e2 : q11EdgeS002G011082E2AtanH4 = N3.frac (13232828930758456816140335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanH4_exact : hsum (-q11EdgeS002G011082E2AtanDown ^ 2) 4 2 = q11EdgeS002G011082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge8 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (-7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E2AtanH4 = N3.frac (13232828930758456816140335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_00a4859ad978e1e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7261676111384900625289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7261676111384900625289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH5) = N3.frac (-7261676111384900625289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7261676111384900625289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13232828930758456816140335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH5)) = N3.frac (13232828930758456816140335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13232828930758456816140335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13232828930758456816140335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH5)) = q11EdgeS002G011082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E2AtanDown ^ 2) 4 1 q11EdgeS002G011082E2AtanH5 q11EdgeS002G011082E2AtanH4 q11EdgeS002G011082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c79e6f8f867156d : q11EdgeS002G011082E2AtanH3 = N3.frac (144016014471631667120445319614465858817593804231919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanH3_exact : hsum (-q11EdgeS002G011082E2AtanDown ^ 2) 3 3 = q11EdgeS002G011082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge8 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (-7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E2AtanH3 = N3.frac (144016014471631667120445319614465858817593804231919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c79e6f8f867156d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E2AtanH4 = N3.frac (13232828930758456816140335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_00a4859ad978e1e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7261676111384900625289 : Int) * (13232828930758456816140335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-96092517732531683102782689206594304049073931815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH4) = N3.frac (-96092517732531683102782689206594304049073931815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-96092517732531683102782689206594304049073931815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144016014471631667120445319614465858817593804231919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH4)) = N3.frac (144016014471631667120445319614465858817593804231919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144016014471631667120445319614465858817593804231919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144016014471631667120445319614465858817593804231919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH4)) = q11EdgeS002G011082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E2AtanDown ^ 2) 3 2 q11EdgeS002G011082E2AtanH4 q11EdgeS002G011082E2AtanH3 q11EdgeS002G011082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f630e566481c2aa : q11EdgeS002G011082E2AtanH2 = N3.frac (1219196027631692791309518154821078134655463535533998082201121663108423506813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanH2_exact : hsum (-q11EdgeS002G011082E2AtanDown ^ 2) 2 4 = q11EdgeS002G011082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge8 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (-7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E2AtanH2 = N3.frac (1219196027631692791309518154821078134655463535533998082201121663108423506813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f630e566481c2aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E2AtanH3 = N3.frac (144016014471631667120445319614465858817593804231919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c79e6f8f867156d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7261676111384900625289 : Int) * (144016014471631667120445319614465858817593804231919 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1045797651945509818341402638752879362596561000161171155430286877472399591 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH3) = N3.frac (-1045797651945509818341402638752879362596561000161171155430286877472399591) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1045797651945509818341402638752879362596561000161171155430286877472399591 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219196027631692791309518154821078134655463535533998082201121663108423506813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH3)) = N3.frac (1219196027631692791309518154821078134655463535533998082201121663108423506813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219196027631692791309518154821078134655463535533998082201121663108423506813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219196027631692791309518154821078134655463535533998082201121663108423506813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH3)) = q11EdgeS002G011082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E2AtanDown ^ 2) 2 3 q11EdgeS002G011082E2AtanH3 q11EdgeS002G011082E2AtanH2 q11EdgeS002G011082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5ff968eb0eaeb572 : q11EdgeS002G011082E2AtanH1 = N3.frac (2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanH1_exact : hsum (-q11EdgeS002G011082E2AtanDown ^ 2) 1 5 = q11EdgeS002G011082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge8 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (-7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E2AtanH1 = N3.frac (2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ff968eb0eaeb572
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E2AtanH2 = N3.frac (1219196027631692791309518154821078134655463535533998082201121663108423506813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f630e566481c2aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7261676111384900625289 : Int) * (1219196027631692791309518154821078134655463535533998082201121663108423506813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8853406668948428762528539868953609892619951255564847157246874010756367531882403655418349851593957 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH2) = N3.frac (-8853406668948428762528539868953609892619951255564847157246874010756367531882403655418349851593957) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8853406668948428762528539868953609892619951255564847157246874010756367531882403655418349851593957 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH2)) = N3.frac (2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH2)) = q11EdgeS002G011082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E2AtanDown ^ 2) 1 4 q11EdgeS002G011082E2AtanH2 q11EdgeS002G011082E2AtanH1 q11EdgeS002G011082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_88db21387238b3b3 : q11EdgeS002G011082E2AtanH0 = N3.frac (8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanH0_exact : hsum (-q11EdgeS002G011082E2AtanDown ^ 2) 0 6 = q11EdgeS002G011082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge8 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (-7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082E2AtanH0 = N3.frac (8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88db21387238b3b3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082E2AtanH1 = N3.frac (2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ff968eb0eaeb572
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7261676111384900625289 : Int) * (2458211619819702716403721530756879082473503772066369102131586183023907415744757431621102860560151323 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-17850736596373516532392001592379464836668396136364957818100504162820699247392745075848879865058007092731533674019160607347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH1) = N3.frac (-17850736596373516532392001592379464836668396136364957818100504162820699247392745075848879865058007092731533674019160607347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-17850736596373516532392001592379464836668396136364957818100504162820699247392745075848879865058007092731533674019160607347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH1)) = N3.frac (8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082E2AtanDown ^ 2)) * q11EdgeS002G011082E2AtanH1)) = q11EdgeS002G011082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082E2AtanDown ^ 2) 0 5 q11EdgeS002G011082E2AtanH1 q11EdgeS002G011082E2AtanH0 q11EdgeS002G011082E2AtanH1_exact hBridge33
theorem q11EdgeS002G011082E2AtanP0_exact : (q11EdgeS002G011082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_904dacf95efafea3 : q11EdgeS002G011082E2AtanP1 = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanP1_exact : (q11EdgeS002G011082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G011082E2AtanP1 = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_904dacf95efafea3
  have hBridge2 : q11EdgeS002G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge10 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7261676111384900625289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E2AtanP0 * (q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7261676111384900625289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7261676111384900625289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E2AtanP0 * (q11EdgeS002G011082E2AtanDown ^ 2)) = q11EdgeS002G011082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2AtanDown ^ 2) 0 q11EdgeS002G011082E2AtanP0 q11EdgeS002G011082E2AtanP1 q11EdgeS002G011082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_73e9885c7abf5de3 : q11EdgeS002G011082E2AtanP2 = N3.frac (52731939946658131672688336033505863186333521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanP2_exact : (q11EdgeS002G011082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G011082E2AtanP2 = N3.frac (52731939946658131672688336033505863186333521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73e9885c7abf5de3
  have hBridge2 : q11EdgeS002G011082E2AtanP1 = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_904dacf95efafea3
  have hBridge3 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge10 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7261676111384900625289 : Int) * (7261676111384900625289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (52731939946658131672688336033505863186333521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E2AtanP1 * (q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (52731939946658131672688336033505863186333521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52731939946658131672688336033505863186333521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (52731939946658131672688336033505863186333521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E2AtanP1 * (q11EdgeS002G011082E2AtanDown ^ 2)) = q11EdgeS002G011082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2AtanDown ^ 2) 1 q11EdgeS002G011082E2AtanP1 q11EdgeS002G011082E2AtanP2 q11EdgeS002G011082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5186e3acbe873cc8 : q11EdgeS002G011082E2AtanP3 = N3.frac (382922268617630525709624073109584258301545827919484289152201012569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanP3_exact : (q11EdgeS002G011082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G011082E2AtanP3 = N3.frac (382922268617630525709624073109584258301545827919484289152201012569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5186e3acbe873cc8
  have hBridge2 : q11EdgeS002G011082E2AtanP2 = N3.frac (52731939946658131672688336033505863186333521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_73e9885c7abf5de3
  have hBridge3 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge10 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52731939946658131672688336033505863186333521 : Int) * (7261676111384900625289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (382922268617630525709624073109584258301545827919484289152201012569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E2AtanP2 * (q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (382922268617630525709624073109584258301545827919484289152201012569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (382922268617630525709624073109584258301545827919484289152201012569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (382922268617630525709624073109584258301545827919484289152201012569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E2AtanP2 * (q11EdgeS002G011082E2AtanDown ^ 2)) = q11EdgeS002G011082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2AtanDown ^ 2) 2 q11EdgeS002G011082E2AtanP2 q11EdgeS002G011082E2AtanP3 q11EdgeS002G011082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0af14a2c8d63bfd8 : q11EdgeS002G011082E2AtanP4 = N3.frac (2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanP4_exact : (q11EdgeS002G011082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G011082E2AtanP4 = N3.frac (2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0af14a2c8d63bfd8
  have hBridge2 : q11EdgeS002G011082E2AtanP3 = N3.frac (382922268617630525709624073109584258301545827919484289152201012569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5186e3acbe873cc8
  have hBridge3 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge10 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (382922268617630525709624073109584258301545827919484289152201012569 : Int) * (7261676111384900625289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E2AtanP3 * (q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E2AtanP3 * (q11EdgeS002G011082E2AtanDown ^ 2)) = q11EdgeS002G011082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2AtanDown ^ 2) 3 q11EdgeS002G011082E2AtanP3 q11EdgeS002G011082E2AtanP4 q11EdgeS002G011082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc9a3c31dcefac9f : q11EdgeS002G011082E2AtanP5 = N3.frac (20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanP5_exact : (q11EdgeS002G011082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G011082E2AtanP5 = N3.frac (20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc9a3c31dcefac9f
  have hBridge2 : q11EdgeS002G011082E2AtanP4 = N3.frac (2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0af14a2c8d63bfd8
  have hBridge3 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge10 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2780657490537959602597956865485593589834994804613732172257853232883411888587427048257441 : Int) * (7261676111384900625289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E2AtanP4 * (q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E2AtanP4 * (q11EdgeS002G011082E2AtanDown ^ 2)) = q11EdgeS002G011082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2AtanDown ^ 2) 4 q11EdgeS002G011082E2AtanP4 q11EdgeS002G011082E2AtanP5 q11EdgeS002G011082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e761324d1f840bc7 : q11EdgeS002G011082E2AtanP6 = N3.frac (146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanP6_exact : (q11EdgeS002G011082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G011082E2AtanP6 = N3.frac (146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e761324d1f840bc7
  have hBridge2 : q11EdgeS002G011082E2AtanP5 = N3.frac (20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cc9a3c31dcefac9f
  have hBridge3 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-85215468733 : Int) * (-85215468733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7261676111384900625289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082E2AtanDown ^ 2) = (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanDown) := pow_two q11EdgeS002G011082E2AtanDown
  have hBridge10 : (q11EdgeS002G011082E2AtanDown ^ 2) = N3.frac (7261676111384900625289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20192234072982986591691239159535350932358769639821471192466881648591615727806327903639340561509911618747025449 : Int) * (7261676111384900625289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082E2AtanP5 * (q11EdgeS002G011082E2AtanDown ^ 2)) = N3.frac (146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082E2AtanP5 * (q11EdgeS002G011082E2AtanDown ^ 2)) = q11EdgeS002G011082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082E2AtanDown ^ 2) 5 q11EdgeS002G011082E2AtanP5 q11EdgeS002G011082E2AtanP6 q11EdgeS002G011082E2AtanP5_exact hBridge19
def q11EdgeS002G011082E2AtanSeries : QI := ⟨((-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317 : Rat) / (45045 * 2 ^ 520)), ((-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G011082E2AtanShifted : QI := ⟨((5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G011082E2AtanPositive : QI := ⟨((3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151 : Rat) / (859165191650390625 * 2 ^ 520)), ((17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G011082E2AtanValue : QI := ⟨((1302368348169 : Rat) / 1099511627776), ((1302368348171 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_84682822d11cb482 : q11EdgeS002G011082E2AtanSeries.lo = N3.frac (-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3ac2a5bbf06dc02c : q11EdgeS002G011082E2AtanSeries.hi = N3.frac (-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanSeries_exact : atser q11EdgeS002G011082E2AtanRatio = q11EdgeS002G011082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082E2AtanRatio q11EdgeS002G011082E2AtanDown q11EdgeS002G011082E2AtanUp q11EdgeS002G011082E2AtanH0 q11EdgeS002G011082E2AtanP6 q11EdgeS002G011082E2AtanSeries
    q11EdgeS002G011082E2AtanDown_exact q11EdgeS002G011082E2AtanUp_exact q11EdgeS002G011082E2AtanH0_exact q11EdgeS002G011082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E2AtanDown = N3.frac (-85215468733) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082E2AtanUp = N3.frac (-21303867183) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G011082E2AtanH0 = N3.frac (8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_88db21387238b3b3
  have hBridge7 : q11EdgeS002G011082E2AtanP6 = N3.frac (146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e761324d1f840bc7
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-85215468733 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85215468732 rfl
  have hBridge11 : q11EdgeS002G011082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-85215468733 : Int) * (8929645090974764746625367929398056679715762176016894514140134166250523311040961994315872269250619578832672957211550903940493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-760943892046747005758084708052241050501280327037631716949467829424546493056898730508865537085947930060893271024075562921178967734105369 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanH0) = N3.frac (-760943892046747005758084708052241050501280327037631716949467829424546493056898730508865537085947930060893271024075562921178967734105369) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G011082E2AtanDown) = N3.frac (85215468733) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-85215468733) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (85215468733 : Int) * (146629463803272787762990585293386236610039653775408591241261431202550435938469961832325971749711602012441399803339205109028895979761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12495098488064347508686869235641924477535374030188476211219291150119767263570206544382277234301390323058539981936204381961525741356832896312813 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G011082E2AtanDown) * q11EdgeS002G011082E2AtanP6) = N3.frac (12495098488064347508686869235641924477535374030188476211219291150119767263570206544382277234301390323058539981936204381961525741356832896312813) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (12495098488064347508686869235641924477535374030188476211219291150119767263570206544382277234301390323058539981936204381961525741356832896312813 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12495098488064347508686869235641924477535374030188476211219291150119767263570206544382277234301390323058539981936204381961525741356832896312813 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G011082E2AtanDown) * q11EdgeS002G011082E2AtanP6) / (13 : Rat)) = N3.frac (12495098488064347508686869235641924477535374030188476211219291150119767263570206544382277234301390323058539981936204381961525741356832896312813) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-760943892046747005758084708052241050501280327037631716949467829424546493056898730508865537085947930060893271024075562921178967734105369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12495098488064347508686869235641924477535374030188476211219291150119767263570206544382277234301390323058539981936204381961525741356832896312813 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanH0) - (((-q11EdgeS002G011082E2AtanDown) * q11EdgeS002G011082E2AtanP6) / (13 : Rat))) = N3.frac (-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-760943892046747005758084708052241050501280327037631716949467829424546493056898730508865537085947930060893271024075562921178967734105369 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12495098488064347508686869235641924477535374030188476211219291150119767263570206544382277234301390323058539981936204381961525741356832896312813 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11959021338853630550131481128029380687028164142250839976533596511148554058981984186383079257805276741508649919867392906544574530064528230129555014422466663869227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanH0) + (((-q11EdgeS002G011082E2AtanDown) * q11EdgeS002G011082E2AtanP6) / (13 : Rat))) = N3.frac (-11959021338853630550131481128029380687028164142250839976533596511148554058981984186383079257805276741508649919867392906544574530064528230129555014422466663869227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-21303867183 : Int) * 1099511627776 - (-85215468733 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G011082E2AtanUp - q11EdgeS002G011082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11959021338853630550131481128029380687028164142250839976533596511148554058981984186383079257805276741508649919867392906544574530064528230129555014422466663869227 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanH0) + (((-q11EdgeS002G011082E2AtanDown) * q11EdgeS002G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G011082E2AtanUp - q11EdgeS002G011082E2AtanDown)) = N3.frac (-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G011082E2AtanSeries.lo = N3.frac (-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84682822d11cb482
  have hBridge53 : q11EdgeS002G011082E2AtanSeries.hi = N3.frac (-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ac2a5bbf06dc02c
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanH0) - (((-q11EdgeS002G011082E2AtanDown) * q11EdgeS002G011082E2AtanP6) / (13 : Rat))) = q11EdgeS002G011082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G011082E2AtanDown * q11EdgeS002G011082E2AtanH0) + (((-q11EdgeS002G011082E2AtanDown) * q11EdgeS002G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G011082E2AtanUp - q11EdgeS002G011082E2AtanDown)) = q11EdgeS002G011082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4796315c0784f6ea : q11EdgeS002G011082E2AtanShifted.lo = N3.frac (5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4481a07e4a32be2a : q11EdgeS002G011082E2AtanShifted.hi = N3.frac (1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanShifted_exact : atanS q11EdgeS002G011082E2AtanReduced = q11EdgeS002G011082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082E2AtanReduced q11EdgeS002G011082E2AtanRatio q11EdgeS002G011082E2AtanIndex q11EdgeS002G011082E2AtanSeries q11EdgeS002G011082E2AtanShifted
    q11EdgeS002G011082E2AtanIndex_exact q11EdgeS002G011082E2AtanRatio_exact q11EdgeS002G011082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G011082E2AtanSeries.lo = N3.frac (-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84682822d11cb482
  have hBridge9 : q11EdgeS002G011082E2AtanSeries.hi = N3.frac (-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3ac2a5bbf06dc02c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11959021338853717141164003413957615887031967140787469296675625717288697808669654516370215799336629310689883628502331702226649347960895223502942617274438111663317 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G011082E2AtanSeries.lo) = N3.frac (5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11959021338713011386682497257966796639812130966008394373197252885658103333735659316407942915446957553096154924026498502432210768736202776065081473610844822891307 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G011082E2AtanSeries.hi) = N3.frac (1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G011082E2AtanShifted.lo = N3.frac (5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4796315c0784f6ea
  have hBridge21 : q11EdgeS002G011082E2AtanShifted.hi = N3.frac (1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4481a07e4a32be2a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G011082E2AtanSeries.lo) = q11EdgeS002G011082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G011082E2AtanSeries.hi) = q11EdgeS002G011082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G011082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_776fb62360b97cbd : q11EdgeS002G011082E2AtanPositive.lo = N3.frac (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dbac6faf8adb1737 : q11EdgeS002G011082E2AtanPositive.hi = N3.frac (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082E2AtanPositive_exact : atanP q11EdgeS002G011082E2AtanMagnitude = q11EdgeS002G011082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082E2AtanMagnitude q11EdgeS002G011082E2AtanReduced q11EdgeS002G011082E2AtanShifted q11EdgeS002G011082E2AtanPositive
    q11EdgeS002G011082E2AtanReduced_exact q11EdgeS002G011082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E2AtanMagnitude = N3.frac (30919922677488487561) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (1 : Int) * 12576226293750000000 < (30919922677488487561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18343696383738487560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082E2AtanShifted.lo = N3.frac (5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4796315c0784f6ea
  have hBridge24 : q11EdgeS002G011082E2AtanShifted.hi = N3.frac (1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4481a07e4a32be2a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1139195455563178598264619242594911279366034987821641802228923213817925274135876661562717382551152366269640710440798894079436884324026038414389332892501969700287018956156345281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082E2AtanShifted.hi) = N3.frac (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5695977277802474244886393621909043653402372277639094173286957331127087453994557219554673941236506625618942244107811569967562273545216492439015696784600292409909187402376475963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082E2AtanShifted.lo) = N3.frac (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082E2AtanPositive.lo = N3.frac (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776fb62360b97cbd
  have hBridge46 : q11EdgeS002G011082E2AtanPositive.hi = N3.frac (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbac6faf8adb1737
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082E2AtanShifted.hi) = q11EdgeS002G011082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082E2AtanShifted.lo) = q11EdgeS002G011082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082E2AtanValue_exact : atanI q11EdgeS002G011082E2AtanArgument = q11EdgeS002G011082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082E2AtanArgument q11EdgeS002G011082E2AtanMagnitude q11EdgeS002G011082E2AtanPositive q11EdgeS002G011082E2AtanValue
    q11EdgeS002G011082E2AtanMagnitude_exact q11EdgeS002G011082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E2AtanArgument = N3.frac (30919922677488487561) (12576226293750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12576226293750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12576226293749999999 rfl
  have hInt7 : (0 : Int) * 12576226293750000000 ≤ (30919922677488487561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30919922677488487561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082E2AtanPositive.lo = N3.frac (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_776fb62360b97cbd
  have hBridge10 : q11EdgeS002G011082E2AtanPositive.hi = N3.frac (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dbac6faf8adb1737
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1302368348169 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 658892459706049074350579086106234905346213649140668060542904892636887029712241931172875720731442115603353967872792522470226247855371387647728890698276483514081172486331826176 rfl
  have hInt13 : (3493079140128920787729974482978168412019851574964743509348633251516598156701063668959003806988825104027694654758771724802608958767920380667031421503221019128409964990272857151 : Int) * 1099511627776 < ((1302368348169 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2290105138947585136344303511765749170885759170139529008302592300880919907468729375321462305444964939573879845857726345501977578566816762954014779806992354885918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G011082E2AtanPositive.lo) = N3.frac (1302368348169) 1099511627776 := root129_rdn_cert (1302368348169 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1302368348171 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3303542123655768720796585649026287223868756205165225201551982384685592231004485707388975898725512403239614658429420998754958269622144688395001287860820513405000089241839992831 rfl
  have hInt17 : (17465395700658022685160299945922695658794432601239631986506624316027534626911281862891877179892905008530093032544451700822097787257778574667393170854569355498619324092401257157 : Int) * 1099511627776 ≤ (1302368348171 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11441445869612402332677827340333633157291107891235760142675503582903442454900370825082714232156522872646554410223173341106060862488796064613717064665523678594999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G011082E2AtanPositive.hi) = N3.frac (1302368348171) 1099511627776 := root129_rup_cert (1302368348171 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082E2AtanValue.lo = N3.frac (1302368348169) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G011082E2AtanValue.hi = N3.frac (1302368348171) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1302368348169 : Int) * 1099511627776 = (1302368348169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082E2AtanPositive.lo) = q11EdgeS002G011082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1302368348171 : Int) * 1099511627776 = (1302368348171 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082E2AtanPositive.hi) = q11EdgeS002G011082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082E2 : EV := ⟨⟨((-594758831433 : Rat) / 1099511627776), ((-594758831389 : Rat) / 1099511627776)⟩, ⟨((-940403479109 : Rat) / 1099511627776), ((-117550434875 : Rat) / 137438953472)⟩, ⟨((1302368348169 : Rat) / 1099511627776), ((1302368348171 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G011082E2AtU_exact : edge q11EdgeS002G011082E2U q11EdgeS002G011082Y = q11EdgeS002G011082E2 := by
  refine q11Edge082_exact q11EdgeS002G011082E2U q11EdgeS002G011082Y q11EdgeS002G011082E2LogArgument q11EdgeS002G011082E2AtanArgument q11EdgeS002G011082E2LogValue q11EdgeS002G011082E2AtanValue q11EdgeS002G011082E2
    q11EdgeS002G011082E2LogArgument_exact q11EdgeS002G011082E2AtanArgument_exact q11EdgeS002G011082E2LogValue_exact q11EdgeS002G011082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082E2U = N3.frac (30919922677488487561) (78511046564278445000) := rfl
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
  have hInt18 : (0 : Int) * 78511046564278445000 ≤ (30919922677488487561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30919922677488487561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082E2LogValue.lo = N3.frac (-940403479109) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G011082E2LogValue.hi = N3.frac (-117550434875) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-940403479109 : Int) * (1099511627776 : Int) = (-940403479109 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.lo) = N3.frac (-940403479109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-117550434875 : Int) * (137438953472 : Int) = (-117550434875 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.hi) = N3.frac (-117550434875) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082E2AtanValue.lo = N3.frac (1302368348169) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G011082E2AtanValue.hi = N3.frac (1302368348171) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-940403479109 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2039915106885 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2039915106885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17264761721257425055372017664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30919922677488487561 : Int) * (-2039915106885 : Int) * (17264761721257425055372017664000 : Int) = (-12614803474704972697270861591497 : Int) * 78511046564278445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.lo) - (1 : Rat))) = N3.frac (-12614803474704972697270861591497) (17264761721257425055372017664000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (1302368348169 : Int) * (1079047607578589065960751104 : Int) = (204735988304884155858046875 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082E2AtanValue.lo) = N3.frac (204735988304884155858046875) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17264761721257425055372017664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17264761721257425055372017664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12614803474704972697270861591497 : Int) * 1079047607578589065960751104 + (204735988304884155858046875 : Int) * 17264761721257425055372017664000) * (17264761721257425055372017664000 : Int) = (-9339027661826826203542111591497 : Int) * 17264761721257425055372017664000 * 1079047607578589065960751104 := rfl
  have hBridge57 : ((q11EdgeS002G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E2AtanValue.lo)) = N3.frac (-9339027661826826203542111591497) (17264761721257425055372017664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-117550434875 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-254989388347 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.hi) - (1 : Rat)) = N3.frac (-254989388347) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30919922677488487561 : Int) * (-254989388347 : Int) * (10790476075785890659607511040000 : Int) = (-7884252171269323989313507851667 : Int) * 78511046564278445000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.hi) - (1 : Rat))) = N3.frac (-7884252171269323989313507851667) (10790476075785890659607511040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (1302368348171 : Int) * (1079047607578589065960751104 : Int) = (204735988305198561515390625 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082E2AtanValue.hi) = N3.frac (204735988305198561515390625) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10790476075785890659607511040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7884252171269323989313507851667 : Int) * 1079047607578589065960751104 + (204735988305198561515390625 : Int) * 10790476075785890659607511040000) * (10790476075785890659607511040000 : Int) = (-5836892288217338374159601601667 : Int) * 10790476075785890659607511040000 * 1079047607578589065960751104 := rfl
  have hBridge77 : ((q11EdgeS002G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E2AtanValue.hi)) = N3.frac (-5836892288217338374159601601667) (10790476075785890659607511040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17264761721257425055372017664000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-594758831433 : Int) * 17264761721257425055372017664000 ≤ (-9339027661826826203542111591497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3950864427199131996970001891328 rfl
  have hInt80 : (-9339027661826826203542111591497 : Int) * 1099511627776 < ((-594758831433 : Int)+1) * 17264761721257425055372017664000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13313897294058293058402015772671 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E2AtanValue.lo))) = N3.frac (-594758831433) 1099511627776 := root129_rdn_cert (-594758831433 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10790476075785890659607511040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-594758831389 : Int)-1) * 10790476075785890659607511040000 < (-5836892288217338374159601601667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5142343520066649148383620497407 rfl
  have hInt84 : (-5836892288217338374159601601667 : Int) * 1099511627776 ≤ (-594758831389 : Int) * 10790476075785890659607511040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5648132555719241511223890542592 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E2AtanValue.hi))) = N3.frac (-594758831389) 1099511627776 := root129_rup_cert (-594758831389 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082E2.g.lo = N3.frac (-594758831433) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-594758831433 : Int) * 1099511627776 = (-594758831433 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E2AtanValue.lo))) = q11EdgeS002G011082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082E2.g.hi = N3.frac (-594758831389) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-594758831389 : Int) * 1099511627776 = (-594758831389 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082E2AtanValue.hi))) = q11EdgeS002G011082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082E2.l.lo = N3.frac (-940403479109) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-940403479109 : Int) * 1099511627776 = (-940403479109 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.lo) = q11EdgeS002G011082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082E2.l.hi = N3.frac (-117550434875) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-117550434875 : Int) * 137438953472 = (-117550434875 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082E2LogValue.hi) = q11EdgeS002G011082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082E2.a.lo = N3.frac (1302368348169) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1302368348169 : Int) * 1099511627776 = (1302368348169 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G011082E2AtanValue.lo = q11EdgeS002G011082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082E2.a.hi = N3.frac (1302368348171) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1302368348171 : Int) * 1099511627776 = (1302368348171 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G011082E2AtanValue.hi = q11EdgeS002G011082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082E2_exact : edge (q11EdgeS002G011082X - 2) q11EdgeS002G011082Y = q11EdgeS002G011082E2 := by
  rw [q11EdgeS002G011082E2U_exact]
  exact q11EdgeS002G011082E2AtU_exact

end Li2Lean.P0.Q11Data
end
