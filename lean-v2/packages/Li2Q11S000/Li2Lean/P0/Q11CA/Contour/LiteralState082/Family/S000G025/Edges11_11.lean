/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G025.Coordinates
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
def q11EdgeS000G025082F02U : Rat := ((24536495436469030320749 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082F02LogArgument : Rat := ((602089771122801719578629398644909909819921001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082F02AtanArgument : Rat := ((24536495436469030320749 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082F02U_exact : q11EdgeS000G025082X + frequencyEdge 2 = q11EdgeS000G025082F02U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 2 + (5 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (24536495436469030320749 : Int) * 5001913114507205005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G025082X + frequencyEdge 2) = N3.frac (24536495436469030320749) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082F02U = N3.frac (24536495436469030320749) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24536495436469030320749 : Int) * 5001913114507205005000 = (24536495436469030320749 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X + frequencyEdge 2) = q11EdgeS000G025082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082F02LogArgument_exact : q11EdgeS000G025082F02U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082F02LogArgument := by
  have hBridge1 : q11EdgeS000G025082F02U = N3.frac (24536495436469030320749) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24536495436469030320749 : Int) * (24536495436469030320749 : Int) * (25019134805079167728249128057097050025000000 : Int) = (602039608303865550745026898644909909819921001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082F02U * q11EdgeS000G025082F02U) = N3.frac (602039608303865550745026898644909909819921001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02U ^ 2) = (q11EdgeS000G025082F02U * q11EdgeS000G025082F02U) := pow_two q11EdgeS000G025082F02U
  have hBridge8 : (q11EdgeS000G025082F02U ^ 2) = N3.frac (602039608303865550745026898644909909819921001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44794115210000000 : Int) * (44794115210000000 : Int) * (1000765392203166709129965122283882001 : Int) = (2006512757446753344100000000000000 : Int) * 1000382622901441001 * 1000382622901441001 := rfl
  have hBridge14 : (q11EdgeS000G025082Y * q11EdgeS000G025082Y) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G025082Y ^ 2) = (q11EdgeS000G025082Y * q11EdgeS000G025082Y) := pow_two q11EdgeS000G025082Y
  have hBridge16 : (q11EdgeS000G025082Y ^ 2) = N3.frac (2006512757446753344100000000000000) (1000765392203166709129965122283882001) := hBridge15.trans hBridge14
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000765392203166709129965122283882001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((602039608303865550745026898644909909819921001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (602089771122801719578629398644909909819921001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082F02U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (602089771122801719578629398644909909819921001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082F02LogArgument = N3.frac (602089771122801719578629398644909909819921001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602089771122801719578629398644909909819921001 : Int) * 25019134805079167728249128057097050025000000 = (602089771122801719578629398644909909819921001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082F02U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082F02AtanArgument_exact : q11EdgeS000G025082F02U / q11EdgeS000G025082Y = q11EdgeS000G025082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G025082F02U = N3.frac (24536495436469030320749) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24536495436469030320749 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (24536495436469030320749 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082F02U / q11EdgeS000G025082Y) = N3.frac (24536495436469030320749) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082F02AtanArgument = N3.frac (24536495436469030320749) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24536495436469030320749 : Int) * 223970576050000000000 = (24536495436469030320749 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082F02U / q11EdgeS000G025082Y) = q11EdgeS000G025082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082F02LogK : Int := 5
def q11EdgeS000G025082F02LogDown : Rat := ((826872998247 : Rat) / 1099511627776)
def q11EdgeS000G025082F02LogUp : Rat := ((103359124781 : Rat) / 137438953472)
def q11EdgeS000G025082F02LogY : Rat := ((-272638629529 : Rat) / 1926384626023)
theorem q11EdgeS000G025082F02LogK_exact : logRed q11EdgeS000G025082F02LogArgument = q11EdgeS000G025082F02LogK := by
  have hBridge1 : q11EdgeS000G025082F02LogArgument = N3.frac (602089771122801719578629398644909909819921001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-12002209435764683922279592185781480028920999 : Int) * 602089771122801719578629398644909909819921001 + (288835229053582106121313866330820946299864218 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082F02LogArgument.num = (602089771122801719578629398644909909819921001 : Int) ∧ q11EdgeS000G025082F02LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (-12002209435764683922279592185781480028920999) (288835229053582106121313866330820946299864218) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602089771122801719578629398644909909819921001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602089771122801719578629398644909909819921001 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602089771122801719578629398644909909819921001 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400306156881266683651986048913552800400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602089771122801719578629398644909909819921001 : Int) * 1 * (400306156881266683651986048913552800400000000 : Int) = (602089771122801719578629398644909909819921001 : Int) * 25019134805079167728249128057097050025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082F02LogArgument / pow2z (4 : Int)) = N3.frac (602089771122801719578629398644909909819921001) (400306156881266683651986048913552800400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400306156881266683651986048913552800400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400306156881266683651986048913552800399999999 rfl
  have hInt41 : (4 : Int) * 400306156881266683651986048913552800400000000 < (602089771122801719578629398644909909819921001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205044685843338424127944000280518527859763002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G025082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G025082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602089771122801719578629398644909909819921001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G025082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G025082F02LogDown_exact : rdn (q11EdgeS000G025082F02LogArgument / pow2z q11EdgeS000G025082F02LogK) = q11EdgeS000G025082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogArgument = N3.frac (602089771122801719578629398644909909819921001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800612313762533367303972097827105600800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602089771122801719578629398644909909819921001 : Int) * 1 * (800612313762533367303972097827105600800000000 : Int) = (602089771122801719578629398644909909819921001 : Int) * 25019134805079167728249128057097050025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F02LogArgument / pow2z q11EdgeS000G025082F02LogK) = N3.frac (602089771122801719578629398644909909819921001) (800612313762533367303972097827105600800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800612313762533367303972097827105600800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826872998247 : Int) * 800612313762533367303972097827105600800000000 ≤ (602089771122801719578629398644909909819921001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217130886574371364383701603592425043637323776 rfl
  have hInt18 : (602089771122801719578629398644909909819921001 : Int) * 1099511627776 < ((826872998247 : Int)+1) * 800612313762533367303972097827105600800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583481427188162002920270494234680557162676223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082F02LogArgument / pow2z q11EdgeS000G025082F02LogK)) = N3.frac (826872998247) 1099511627776 := root129_rdn_cert (826872998247 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F02LogDown = N3.frac (826872998247) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826872998247 : Int) * 1099511627776 = (826872998247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082F02LogArgument / pow2z q11EdgeS000G025082F02LogK)) = q11EdgeS000G025082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F02LogUp_exact : rup (q11EdgeS000G025082F02LogArgument / pow2z q11EdgeS000G025082F02LogK) = q11EdgeS000G025082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogArgument = N3.frac (602089771122801719578629398644909909819921001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800612313762533367303972097827105600800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602089771122801719578629398644909909819921001 : Int) * 1 * (800612313762533367303972097827105600800000000 : Int) = (602089771122801719578629398644909909819921001 : Int) * 25019134805079167728249128057097050025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F02LogArgument / pow2z q11EdgeS000G025082F02LogK) = N3.frac (602089771122801719578629398644909909819921001) (800612313762533367303972097827105600800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800612313762533367303972097827105600800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826872998248 : Int)-1) * 800612313762533367303972097827105600800000000 < (602089771122801719578629398644909909819921001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217130886574371364383701603592425043637323775 rfl
  have hInt18 : (602089771122801719578629398644909909819921001 : Int) * 1099511627776 ≤ (826872998248 : Int) * 800612313762533367303972097827105600800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583481427188162002920270494234680557162676224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082F02LogArgument / pow2z q11EdgeS000G025082F02LogK)) = N3.frac (826872998248) 1099511627776 := root129_rup_cert (826872998248 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F02LogUp = N3.frac (103359124781) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826872998248 : Int) * 137438953472 = (103359124781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082F02LogArgument / pow2z q11EdgeS000G025082F02LogK)) = q11EdgeS000G025082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F02LogY_exact : logCoordinate q11EdgeS000G025082F02LogDown = q11EdgeS000G025082F02LogY := by
  have hBridge1 : q11EdgeS000G025082F02LogDown = N3.frac (826872998247) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826872998247 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-272638629529 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082F02LogDown - (1 : Rat)) = N3.frac (-272638629529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826872998247 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1926384626023 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082F02LogDown + (1 : Rat)) = N3.frac (1926384626023) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-272638629529 : Int) * 1099511627776 * (1926384626023 : Int) = (-272638629529 : Int) * 1099511627776 * (1926384626023 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082F02LogDown - (1 : Rat)) / (q11EdgeS000G025082F02LogDown + (1 : Rat))) = N3.frac (-272638629529) (1926384626023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082F02LogDown = ((q11EdgeS000G025082F02LogDown - (1 : Rat)) / (q11EdgeS000G025082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082F02LogDown = N3.frac (-272638629529) (1926384626023) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt23 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-272638629529 : Int) * 1926384626023 = (-272638629529 : Int) * 1926384626023 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082F02LogDown = q11EdgeS000G025082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082F02LogH0 : Rat := ((350719900228643448293105526241925061434511966109487454463972977683182294603472496048804569970367750195800921741891187502530036 : Rat) / 348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255)
def q11EdgeS000G025082F02LogH1 : Rat := ((31673149798510917384769065004411290404261864942671499594386146442190837732440158980731955155331246341 : Rat) / 93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095)
def q11EdgeS000G025082F02LogH2 : Rat := ((5132864519059483173934737737574511574615251548657282466584050163456192120736 : Rat) / 25296662148110180921123906591042640379233879802475860509083558166766850225055)
def q11EdgeS000G025082F02LogH3 : Rat := ((1384937460312558977182307525230672631492450606662415 : Rat) / 9543446627288673342131937719706719257722503896353813)
def q11EdgeS000G025082F02LogH4 : Rat := ((41489521401958571053618388 : Rat) / 367384815010399583310856371)
def q11EdgeS000G025082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F02LogP1 : Rat := ((74331822311451310761841 : Rat) / 3710957727377773568796529)
def q11EdgeS000G025082F02LogP2 : Rat := ((5525219808141170883433618183872855503821709281 : Rat) / 13771207254384810017506403635940431829325402447841)
def q11EdgeS000G025082F02LogP3 : Rat := ((410699657010460616471825776092935814354768444936901453893642930346321 : Rat) / 51104367975980163477017993113217455311583595560557293957744561953064343889)
def q11EdgeS000G025082F02LogP4 : Rat := ((30528053928275557186940501703616002979467455111394310768475445245314762791249252828481536961 : Rat) / 189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281)
def q11EdgeS000G025082F02LogP5 : Rat := ((2269205880110981894740073556847794400325619151436713402545419492254020516424018533689366665271374963420071509905201 : Rat) / 703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649)
def q11EdgeS000G025082F02LogP6 : Rat := ((168674208268509992194084217307225710904878080018943869917543259880581642481832696176331338290508510169739294196937563166785526440998235041 : Rat) / 2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321)
theorem q11EdgeS000G025082F02LogH6_exact : hsum (q11EdgeS000G025082F02LogY ^ 2) 6 0 = q11EdgeS000G025082F02LogH6 := by
  have hBridge1 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt2 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge6 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge8 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082F02LogH5_exact : hsum (q11EdgeS000G025082F02LogY ^ 2) 5 1 = q11EdgeS000G025082F02LogH5 := by
  have hBridge1 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt2 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge6 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge8 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74331822311451310761841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3710957727377773568796529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH6)) = q11EdgeS000G025082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 5 0 q11EdgeS000G025082F02LogH6 q11EdgeS000G025082F02LogH5 q11EdgeS000G025082F02LogH6_exact hBridge32
theorem q11EdgeS000G025082F02LogH4_exact : hsum (q11EdgeS000G025082F02LogY ^ 2) 4 2 = q11EdgeS000G025082F02LogH4 := by
  have hBridge1 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt2 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge6 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge8 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogH4 = N3.frac (41489521401958571053618388) (367384815010399583310856371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40820535001155509256761819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74331822311451310761841 : Int) * (1 : Int) * (40820535001155509256761819 : Int) = (74331822311451310761841 : Int) * 3710957727377773568796529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH5) = N3.frac (74331822311451310761841) (40820535001155509256761819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40820535001155509256761819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (367384815010399583310856371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40820535001155509256761819 + (74331822311451310761841 : Int) * 9) * (367384815010399583310856371 : Int) = (41489521401958571053618388 : Int) * 9 * 40820535001155509256761819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH5)) = N3.frac (41489521401958571053618388) (367384815010399583310856371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (367384815010399583310856371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (367384815010399583310856371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41489521401958571053618388 : Int) * 367384815010399583310856371 = (41489521401958571053618388 : Int) * 367384815010399583310856371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH5)) = q11EdgeS000G025082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 4 1 q11EdgeS000G025082F02LogH5 q11EdgeS000G025082F02LogH4 q11EdgeS000G025082F02LogH5_exact hBridge32
theorem q11EdgeS000G025082F02LogH3_exact : hsum (q11EdgeS000G025082F02LogY ^ 2) 3 3 = q11EdgeS000G025082F02LogH3 := by
  have hBridge1 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt2 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge6 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge8 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogH3 = N3.frac (1384937460312558977182307525230672631492450606662415) (9543446627288673342131937719706719257722503896353813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F02LogH4 = N3.frac (41489521401958571053618388) (367384815010399583310856371) := rfl
  have hInt19 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (367384815010399583310856371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1363349518184096191733133959958102751103214842336259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74331822311451310761841 : Int) * (41489521401958571053618388 : Int) * (1363349518184096191733133959958102751103214842336259 : Int) = (3083991732637540778453366467509982912747966332308 : Int) * 3710957727377773568796529 * 367384815010399583310856371 := rfl
  have hBridge23 : ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH4) = N3.frac (3083991732637540778453366467509982912747966332308) (1363349518184096191733133959958102751103214842336259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1363349518184096191733133959958102751103214842336259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9543446627288673342131937719706719257722503896353813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1363349518184096191733133959958102751103214842336259 + (3083991732637540778453366467509982912747966332308 : Int) * 7) * (9543446627288673342131937719706719257722503896353813 : Int) = (1384937460312558977182307525230672631492450606662415 : Int) * 7 * 1363349518184096191733133959958102751103214842336259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH4)) = N3.frac (1384937460312558977182307525230672631492450606662415) (9543446627288673342131937719706719257722503896353813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9543446627288673342131937719706719257722503896353813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9543446627288673342131937719706719257722503896353813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1384937460312558977182307525230672631492450606662415 : Int) * 9543446627288673342131937719706719257722503896353813 = (1384937460312558977182307525230672631492450606662415 : Int) * 9543446627288673342131937719706719257722503896353813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH4)) = q11EdgeS000G025082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 3 2 q11EdgeS000G025082F02LogH4 q11EdgeS000G025082F02LogH3 q11EdgeS000G025082F02LogH4_exact hBridge32
theorem q11EdgeS000G025082F02LogH2_exact : hsum (q11EdgeS000G025082F02LogY ^ 2) 2 4 = q11EdgeS000G025082F02LogH2 := by
  have hBridge1 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt2 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge6 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge8 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogH2 = N3.frac (5132864519059483173934737737574511574615251548657282466584050163456192120736) (25296662148110180921123906591042640379233879802475860509083558166766850225055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F02LogH3 = N3.frac (1384937460312558977182307525230672631492450606662415) (9543446627288673342131937719706719257722503896353813) := rfl
  have hInt19 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9543446627288673342131937719706719257722503896353813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5059332429622036184224781318208528075846775960495172101816711633353370045011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74331822311451310761841 : Int) * (1384937460312558977182307525230672631492450606662415 : Int) * (5059332429622036184224781318208528075846775960495172101816711633353370045011 : Int) = (14706417887489397941991283873196699753695117632422072953467706020564415145 : Int) * 3710957727377773568796529 * 9543446627288673342131937719706719257722503896353813 := rfl
  have hBridge23 : ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH3) = N3.frac (14706417887489397941991283873196699753695117632422072953467706020564415145) (5059332429622036184224781318208528075846775960495172101816711633353370045011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5059332429622036184224781318208528075846775960495172101816711633353370045011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25296662148110180921123906591042640379233879802475860509083558166766850225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5059332429622036184224781318208528075846775960495172101816711633353370045011 + (14706417887489397941991283873196699753695117632422072953467706020564415145 : Int) * 5) * (25296662148110180921123906591042640379233879802475860509083558166766850225055 : Int) = (5132864519059483173934737737574511574615251548657282466584050163456192120736 : Int) * 5 * 5059332429622036184224781318208528075846775960495172101816711633353370045011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH3)) = N3.frac (5132864519059483173934737737574511574615251548657282466584050163456192120736) (25296662148110180921123906591042640379233879802475860509083558166766850225055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25296662148110180921123906591042640379233879802475860509083558166766850225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25296662148110180921123906591042640379233879802475860509083558166766850225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5132864519059483173934737737574511574615251548657282466584050163456192120736 : Int) * 25296662148110180921123906591042640379233879802475860509083558166766850225055 = (5132864519059483173934737737574511574615251548657282466584050163456192120736 : Int) * 25296662148110180921123906591042640379233879802475860509083558166766850225055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH3)) = q11EdgeS000G025082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 2 3 q11EdgeS000G025082F02LogH3 q11EdgeS000G025082F02LogH2 q11EdgeS000G025082F02LogH3_exact hBridge32
theorem q11EdgeS000G025082F02LogH1_exact : hsum (q11EdgeS000G025082F02LogY ^ 2) 1 5 = q11EdgeS000G025082F02LogH1 := by
  have hBridge1 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt2 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge6 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge8 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogH1 = N3.frac (31673149798510917384769065004411290404261864942671499594386146442190837732440158980731955155331246341) (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F02LogH2 = N3.frac (5132864519059483173934737737574511574615251548657282466584050163456192120736) (25296662148110180921123906591042640379233879802475860509083558166766850225055) := rfl
  have hInt19 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25296662148110180921123906591042640379233879802475860509083558166766850225055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74331822311451310761841 : Int) * (5132864519059483173934737737574511574615251548657282466584050163456192120736 : Int) * (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 : Int) = (381535173379482493120934605635798949688872981855603772635143785127342957655355385184534225613634976 : Int) * 3710957727377773568796529 * 25296662148110180921123906591042640379233879802475860509083558166766850225055 := rfl
  have hBridge23 : ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH2) = N3.frac (381535173379482493120934605635798949688872981855603772635143785127342957655355385184534225613634976) (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 + (381535173379482493120934605635798949688872981855603772635143785127342957655355385184534225613634976 : Int) * 3) * (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 : Int) = (31673149798510917384769065004411290404261864942671499594386146442190837732440158980731955155331246341 : Int) * 3 * 93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH2)) = N3.frac (31673149798510917384769065004411290404261864942671499594386146442190837732440158980731955155331246341) (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31673149798510917384769065004411290404261864942671499594386146442190837732440158980731955155331246341 : Int) * 93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 = (31673149798510917384769065004411290404261864942671499594386146442190837732440158980731955155331246341 : Int) * 93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH2)) = q11EdgeS000G025082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 1 4 q11EdgeS000G025082F02LogH2 q11EdgeS000G025082F02LogH1 q11EdgeS000G025082F02LogH2_exact hBridge32
theorem q11EdgeS000G025082F02LogH0_exact : hsum (q11EdgeS000G025082F02LogY ^ 2) 0 6 = q11EdgeS000G025082F02LogH0 := by
  have hBridge1 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt2 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge6 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge8 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F02LogH0 = N3.frac (350719900228643448293105526241925061434511966109487454463972977683182294603472496048804569970367750195800921741891187502530036) (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F02LogH1 = N3.frac (31673149798510917384769065004411290404261864942671499594386146442190837732440158980731955155331246341) (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095) := rfl
  have hInt19 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74331822311451310761841 : Int) * (31673149798510917384769065004411290404261864942671499594386146442190837732440158980731955155331246341 : Int) * (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 : Int) = (2354322942866893396803725035449784407548802413530187424634360134732694518117537396438496140395239904086346906329868753673781 : Int) * 3710957727377773568796529 * 93874843875394304674944391196326474363718975882447687465253007971190484324354410786642262789152834095 := rfl
  have hBridge23 : ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH1) = N3.frac (2354322942866893396803725035449784407548802413530187424634360134732694518117537396438496140395239904086346906329868753673781) (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 + (2354322942866893396803725035449784407548802413530187424634360134732694518117537396438496140395239904086346906329868753673781 : Int) * 1) * (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 : Int) = (350719900228643448293105526241925061434511966109487454463972977683182294603472496048804569970367750195800921741891187502530036 : Int) * 1 * 348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH1)) = N3.frac (350719900228643448293105526241925061434511966109487454463972977683182294603472496048804569970367750195800921741891187502530036) (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350719900228643448293105526241925061434511966109487454463972977683182294603472496048804569970367750195800921741891187502530036 : Int) * 348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 = (350719900228643448293105526241925061434511966109487454463972977683182294603472496048804569970367750195800921741891187502530036 : Int) * 348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F02LogY ^ 2) * q11EdgeS000G025082F02LogH1)) = q11EdgeS000G025082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 0 5 q11EdgeS000G025082F02LogH1 q11EdgeS000G025082F02LogH0 q11EdgeS000G025082F02LogH1_exact hBridge32
theorem q11EdgeS000G025082F02LogP0_exact : (q11EdgeS000G025082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F02LogP0 := by
  have hBridge1 : q11EdgeS000G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082F02LogP1_exact : (q11EdgeS000G025082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F02LogP1 := by
  have hBridge1 : q11EdgeS000G025082F02LogP1 = N3.frac (74331822311451310761841) (3710957727377773568796529) := rfl
  have hBridge2 : q11EdgeS000G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt4 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge8 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge10 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74331822311451310761841 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1 * 3710957727377773568796529 := rfl
  have hBridge15 : (q11EdgeS000G025082F02LogP0 * (q11EdgeS000G025082F02LogY ^ 2)) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74331822311451310761841 : Int) * 3710957727377773568796529 = (74331822311451310761841 : Int) * 3710957727377773568796529 := rfl
  have hBridge19 : (q11EdgeS000G025082F02LogP0 * (q11EdgeS000G025082F02LogY ^ 2)) = q11EdgeS000G025082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 0 q11EdgeS000G025082F02LogP0 q11EdgeS000G025082F02LogP1 q11EdgeS000G025082F02LogP0_exact hBridge19
theorem q11EdgeS000G025082F02LogP2_exact : (q11EdgeS000G025082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F02LogP2 := by
  have hBridge1 : q11EdgeS000G025082F02LogP2 = N3.frac (5525219808141170883433618183872855503821709281) (13771207254384810017506403635940431829325402447841) := rfl
  have hBridge2 : q11EdgeS000G025082F02LogP1 = N3.frac (74331822311451310761841) (3710957727377773568796529) := rfl
  have hBridge3 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt4 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge8 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge10 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge9.trans hBridge8
  have hInt11 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13771207254384810017506403635940431829325402447841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74331822311451310761841 : Int) * (74331822311451310761841 : Int) * (13771207254384810017506403635940431829325402447841 : Int) = (5525219808141170883433618183872855503821709281 : Int) * 3710957727377773568796529 * 3710957727377773568796529 := rfl
  have hBridge15 : (q11EdgeS000G025082F02LogP1 * (q11EdgeS000G025082F02LogY ^ 2)) = N3.frac (5525219808141170883433618183872855503821709281) (13771207254384810017506403635940431829325402447841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13771207254384810017506403635940431829325402447841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13771207254384810017506403635940431829325402447841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5525219808141170883433618183872855503821709281 : Int) * 13771207254384810017506403635940431829325402447841 = (5525219808141170883433618183872855503821709281 : Int) * 13771207254384810017506403635940431829325402447841 := rfl
  have hBridge19 : (q11EdgeS000G025082F02LogP1 * (q11EdgeS000G025082F02LogY ^ 2)) = q11EdgeS000G025082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 1 q11EdgeS000G025082F02LogP1 q11EdgeS000G025082F02LogP2 q11EdgeS000G025082F02LogP1_exact hBridge19
theorem q11EdgeS000G025082F02LogP3_exact : (q11EdgeS000G025082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F02LogP3 := by
  have hBridge1 : q11EdgeS000G025082F02LogP3 = N3.frac (410699657010460616471825776092935814354768444936901453893642930346321) (51104367975980163477017993113217455311583595560557293957744561953064343889) := rfl
  have hBridge2 : q11EdgeS000G025082F02LogP2 = N3.frac (5525219808141170883433618183872855503821709281) (13771207254384810017506403635940431829325402447841) := rfl
  have hBridge3 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt4 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge8 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge10 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge9.trans hBridge8
  have hInt11 : (13771207254384810017506403635940431829325402447841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51104367975980163477017993113217455311583595560557293957744561953064343889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5525219808141170883433618183872855503821709281 : Int) * (74331822311451310761841 : Int) * (51104367975980163477017993113217455311583595560557293957744561953064343889 : Int) = (410699657010460616471825776092935814354768444936901453893642930346321 : Int) * 13771207254384810017506403635940431829325402447841 * 3710957727377773568796529 := rfl
  have hBridge15 : (q11EdgeS000G025082F02LogP2 * (q11EdgeS000G025082F02LogY ^ 2)) = N3.frac (410699657010460616471825776092935814354768444936901453893642930346321) (51104367975980163477017993113217455311583595560557293957744561953064343889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (51104367975980163477017993113217455311583595560557293957744561953064343889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (51104367975980163477017993113217455311583595560557293957744561953064343889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (410699657010460616471825776092935814354768444936901453893642930346321 : Int) * 51104367975980163477017993113217455311583595560557293957744561953064343889 = (410699657010460616471825776092935814354768444936901453893642930346321 : Int) * 51104367975980163477017993113217455311583595560557293957744561953064343889 := rfl
  have hBridge19 : (q11EdgeS000G025082F02LogP2 * (q11EdgeS000G025082F02LogY ^ 2)) = q11EdgeS000G025082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 2 q11EdgeS000G025082F02LogP2 q11EdgeS000G025082F02LogP3 q11EdgeS000G025082F02LogP2_exact hBridge19
theorem q11EdgeS000G025082F02LogP4_exact : (q11EdgeS000G025082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F02LogP4 := by
  have hBridge1 : q11EdgeS000G025082F02LogP4 = N3.frac (30528053928275557186940501703616002979467455111394310768475445245314762791249252828481536961) (189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281) := rfl
  have hBridge2 : q11EdgeS000G025082F02LogP3 = N3.frac (410699657010460616471825776092935814354768444936901453893642930346321) (51104367975980163477017993113217455311583595560557293957744561953064343889) := rfl
  have hBridge3 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt4 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge8 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge10 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge9.trans hBridge8
  have hInt11 : (51104367975980163477017993113217455311583595560557293957744561953064343889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (410699657010460616471825776092935814354768444936901453893642930346321 : Int) * (74331822311451310761841 : Int) * (189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281 : Int) = (30528053928275557186940501703616002979467455111394310768475445245314762791249252828481536961 : Int) * 51104367975980163477017993113217455311583595560557293957744561953064343889 * 3710957727377773568796529 := rfl
  have hBridge15 : (q11EdgeS000G025082F02LogP3 * (q11EdgeS000G025082F02LogY ^ 2)) = N3.frac (30528053928275557186940501703616002979467455111394310768475445245314762791249252828481536961) (189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30528053928275557186940501703616002979467455111394310768475445245314762791249252828481536961 : Int) * 189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281 = (30528053928275557186940501703616002979467455111394310768475445245314762791249252828481536961 : Int) * 189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281 := rfl
  have hBridge19 : (q11EdgeS000G025082F02LogP3 * (q11EdgeS000G025082F02LogY ^ 2)) = q11EdgeS000G025082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 3 q11EdgeS000G025082F02LogP3 q11EdgeS000G025082F02LogP4 q11EdgeS000G025082F02LogP3_exact hBridge19
theorem q11EdgeS000G025082F02LogP5_exact : (q11EdgeS000G025082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F02LogP5 := by
  have hBridge1 : q11EdgeS000G025082F02LogP5 = N3.frac (2269205880110981894740073556847794400325619151436713402545419492254020516424018533689366665271374963420071509905201) (703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649) := rfl
  have hBridge2 : q11EdgeS000G025082F02LogP4 = N3.frac (30528053928275557186940501703616002979467455111394310768475445245314762791249252828481536961) (189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281) := rfl
  have hBridge3 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt4 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge8 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge10 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge9.trans hBridge8
  have hInt11 : (189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30528053928275557186940501703616002979467455111394310768475445245314762791249252828481536961 : Int) * (74331822311451310761841 : Int) * (703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649 : Int) = (2269205880110981894740073556847794400325619151436713402545419492254020516424018533689366665271374963420071509905201 : Int) * 189646149243220817525140184235002978512563587641308459525763652467051483483544264215438914725561281 * 3710957727377773568796529 := rfl
  have hBridge15 : (q11EdgeS000G025082F02LogP4 * (q11EdgeS000G025082F02LogY ^ 2)) = N3.frac (2269205880110981894740073556847794400325619151436713402545419492254020516424018533689366665271374963420071509905201) (703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2269205880110981894740073556847794400325619151436713402545419492254020516424018533689366665271374963420071509905201 : Int) * 703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649 = (2269205880110981894740073556847794400325619151436713402545419492254020516424018533689366665271374963420071509905201 : Int) * 703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649 := rfl
  have hBridge19 : (q11EdgeS000G025082F02LogP4 * (q11EdgeS000G025082F02LogY ^ 2)) = q11EdgeS000G025082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 4 q11EdgeS000G025082F02LogP4 q11EdgeS000G025082F02LogP5 q11EdgeS000G025082F02LogP4_exact hBridge19
theorem q11EdgeS000G025082F02LogP6_exact : (q11EdgeS000G025082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F02LogP6 := by
  have hBridge1 : q11EdgeS000G025082F02LogP6 = N3.frac (168674208268509992194084217307225710904878080018943869917543259880581642481832696176331338290508510169739294196937563166785526440998235041) (2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321) := rfl
  have hBridge2 : q11EdgeS000G025082F02LogP5 = N3.frac (2269205880110981894740073556847794400325619151436713402545419492254020516424018533689366665271374963420071509905201) (703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649) := rfl
  have hBridge3 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hInt4 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge8 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge10 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge9.trans hBridge8
  have hInt11 : (703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2269205880110981894740073556847794400325619151436713402545419492254020516424018533689366665271374963420071509905201 : Int) * (74331822311451310761841 : Int) * (2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321 : Int) = (168674208268509992194084217307225710904878080018943869917543259880581642481832696176331338290508510169739294196937563166785526440998235041 : Int) * 703768843001568797770306669103990458640329623628196499069370944542322424414858502328012270363580828872150656233457209593649 * 3710957727377773568796529 := rfl
  have hBridge15 : (q11EdgeS000G025082F02LogP5 * (q11EdgeS000G025082F02LogY ^ 2)) = N3.frac (168674208268509992194084217307225710904878080018943869917543259880581642481832696176331338290508510169739294196937563166785526440998235041) (2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168674208268509992194084217307225710904878080018943869917543259880581642481832696176331338290508510169739294196937563166785526440998235041 : Int) * 2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321 = (168674208268509992194084217307225710904878080018943869917543259880581642481832696176331338290508510169739294196937563166785526440998235041 : Int) * 2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321 := rfl
  have hBridge19 : (q11EdgeS000G025082F02LogP5 * (q11EdgeS000G025082F02LogY ^ 2)) = q11EdgeS000G025082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02LogY ^ 2) 5 q11EdgeS000G025082F02LogP5 q11EdgeS000G025082F02LogP6 q11EdgeS000G025082F02LogP5_exact hBridge19
def q11EdgeS000G025082F02LogPositive : QI := ⟨((3497288796879 : Rat) / 1099511627776), ((3497288796923 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082F02LogPositive_exact : logPos q11EdgeS000G025082F02LogArgument q11EdgeS000G025082F02LogK = q11EdgeS000G025082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082F02LogArgument q11EdgeS000G025082F02LogK q11EdgeS000G025082F02LogDown q11EdgeS000G025082F02LogUp q11EdgeS000G025082F02LogY q11EdgeS000G025082F02LogH0 q11EdgeS000G025082F02LogP6 q11EdgeS000G025082F02LogPositive
    q11EdgeS000G025082F02LogDown_exact q11EdgeS000G025082F02LogUp_exact q11EdgeS000G025082F02LogY_exact q11EdgeS000G025082F02LogH0_exact q11EdgeS000G025082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F02LogDown = N3.frac (826872998247) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082F02LogUp = N3.frac (103359124781) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G025082F02LogY = N3.frac (-272638629529) (1926384626023) := rfl
  have hBridge7 : q11EdgeS000G025082F02LogH0 = N3.frac (350719900228643448293105526241925061434511966109487454463972977683182294603472496048804569970367750195800921741891187502530036) (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255) := rfl
  have hBridge8 : q11EdgeS000G025082F02LogP6 = N3.frac (168674208268509992194084217307225710904878080018943869917543259880581642481832696176331338290508510169739294196937563166785526440998235041) (2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826872998247 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826872998246 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1926384626023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926384626022 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-272638629529 : Int) * 1 < (0 : Int) * 1926384626023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272638629528 rfl
  have hBridge16 : q11EdgeS000G025082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082F02LogY) = N3.frac (272638629529) (1926384626023) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-272638629529) (1926384626023))
  have hInt18 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-272638629529 : Int) * (350719900228643448293105526241925061434511966109487454463972977683182294603472496048804569970367750195800921741891187502530036 : Int) * (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 : Int) = (-95619792946884963493417064973974794452224473223041953549676385940032122352168273807190945455473251553522184714224192829332161235199033044 : Int) * 1926384626023 * 348365577285776554896301801206475277026963163695957267039338617548449600085354958652366073829972510291714574835561318748856255 := rfl
  have hBridge22 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0) = N3.frac (-95619792946884963493417064973974794452224473223041953549676385940032122352168273807190945455473251553522184714224192829332161235199033044) (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-95619792946884963493417064973974794452224473223041953549676385940032122352168273807190945455473251553522184714224192829332161235199033044 : Int) * (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 : Int) = (-191239585893769926986834129947949588904448946446083907099352771880064244704336547614381890910946503107044369428448385658664322470398066088 : Int) * 1 * 671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) = N3.frac (-191239585893769926986834129947949588904448946446083907099352771880064244704336547614381890910946503107044369428448385658664322470398066088) (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5031054787932830191673231435981784773192891788639045361500702801021332264406855872157923809184391271514915983285200729664501047305436188539965361809105796765383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (272638629529 : Int) * (168674208268509992194084217307225710904878080018943869917543259880581642481832696176331338290508510169739294196937563166785526440998235041 : Int) * (5031054787932830191673231435981784773192891788639045361500702801021332264406855872157923809184391271514915983285200729664501047305436188539965361809105796765383 : Int) = (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689 : Int) * 1926384626023 * 2611656426224386870636326671949441346786399570063303739940274427316108549850202851188747570292875706016032045537531191144970147778319050570051644321 := rfl
  have hBridge32 : ((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) = N3.frac (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689) (5031054787932830191673231435981784773192891788639045361500702801021332264406855872157923809184391271514915983285200729664501047305436188539965361809105796765383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1926384626023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-272638629529 : Int) * (-272638629529 : Int) * (3710957727377773568796529 : Int) = (74331822311451310761841 : Int) * 1926384626023 * 1926384626023 := rfl
  have hBridge37 : (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) = N3.frac (74331822311451310761841) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082F02LogY ^ 2) = (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogY) := pow_two q11EdgeS000G025082F02LogY
  have hBridge39 : (q11EdgeS000G025082F02LogY ^ 2) = N3.frac (74331822311451310761841) (3710957727377773568796529) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3710957727377773568796529 - (74331822311451310761841 : Int) * 1) * (3710957727377773568796529 : Int) = (3636625905066322258034688 : Int) * 1 * 3710957727377773568796529 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2)) = N3.frac (3636625905066322258034688) (3710957727377773568796529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5031054787932830191673231435981784773192891788639045361500702801021332264406855872157923809184391271514915983285200729664501047305436188539965361809105796765383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3710957727377773568796529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4930280945165278289631217654158793031934112855608205813975049101499844253913312002538669279641858185991968281877659155971072882312729009428125796864153433931776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3636625905066322258034688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689 : Int) * 3710957727377773568796529 * (4930280945165278289631217654158793031934112855608205813975049101499844253913312002538669279641858185991968281877659155971072882312729009428125796864153433931776 : Int) = (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689 : Int) * 5031054787932830191673231435981784773192891788639045361500702801021332264406855872157923809184391271514915983285200729664501047305436188539965361809105796765383 * (3636625905066322258034688 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))) = N3.frac (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689) (4930280945165278289631217654158793031934112855608205813975049101499844253913312002538669279641858185991968281877659155971072882312729009428125796864153433931776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4930280945165278289631217654158793031934112855608205813975049101499844253913312002538669279641858185991968281877659155971072882312729009428125796864153433931776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689 : Int) * (2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888 : Int) = (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689 : Int) * 1 * 4930280945165278289631217654158793031934112855608205813975049101499844253913312002538669279641858185991968281877659155971072882312729009428125796864153433931776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2)))) = N3.frac (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689) (2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G025082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G025082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G025082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((103359124781 : Int) * 1099511627776 - (826872998247 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G025082F02LogUp - q11EdgeS000G025082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826872998247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826872998247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826872998247 : Int) = (1 : Int) * 1099511627776 * (826872998247 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082F02LogUp - q11EdgeS000G025082F02LogDown) / q11EdgeS000G025082F02LogDown) = N3.frac (1) (826872998247) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-191239585893769926986834129947949588904448946446083907099352771880064244704336547614381890910946503107044369428448385658664322470398066088 : Int) * 2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888 - (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689 : Int) * 671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865) * (135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840 : Int) = (-38637046232275942760099811490447004241162471337011812288338236804721219347638067126174735068875926786886955808080274520104958672625677664381254540173653294160703 : Int) * 671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 * 2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) = N3.frac (-38637046232275942760099811490447004241162471337011812288338236804721219347638067126174735068875926786886955808080274520104958672625677664381254540173653294160703) (135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2586035270539191302582902631556831519664537497124207685171391492676653232242890931507366279414197923942167811424934898170557103416443782029599369311603916800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38637046232275942760099811490447004241162471337011812288338236804721219347638067126174735068875926786886955808080274520104958672625677664381254540173653294160703 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840) * (2586035270539191302582902631556831519664537497124207685171391492676653232242890931507366279414197923942167811424934898170557103416443782029599369311603916800000000000000000000 : Int) = (8225572109943630515618933436916246600119635141769670186928207018824865996372321134568919228056595572636889365867887792201189747754007777643307762752794836873535629838486950653 : Int) * 135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) + ((q11EdgeS000G025082F02LogK : Rat) * L2.lo)) = N3.frac (8225572109943630515618933436916246600119635141769670186928207018824865996372321134568919228056595572636889365867887792201189747754007777643307762752794836873535629838486950653) (2586035270539191302582902631556831519664537497124207685171391492676653232242890931507366279414197923942167811424934898170557103416443782029599369311603916800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-191239585893769926986834129947949588904448946446083907099352771880064244704336547614381890910946503107044369428448385658664322470398066088 : Int) * 2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888 + (45987104979215684318637608787850640570178710217197655052294644608412867205642712565778014598538721881189280337072799850573275181146551680286065125689 : Int) * 671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865) * (135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840 : Int) = (-38637046227217361212386086215396867274498900874292154164446494748968808440712651733554036686640345181047696401149453683026950689062617394455133855342186130334913 : Int) * 671086092318947172101053674862877166741581757383833570342565467195331907943890420902746847199044401526675099880061237739300155047159323865 * 2465140472582639144815608827079396515967056427804102906987524550749922126956656001269334639820929092995984140938829577985536441156364504714062898432076716965888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) = N3.frac (-38637046227217361212386086215396867274498900874292154164446494748968808440712651733554036686640345181047696401149453683026950689062617394455133855342186130334913) (135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826872998247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45194241997348384321619495163122269459396034509741886628104616763748572327538693356604468396717033371593042583878542263068168087866682586424486471254739811041280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38637046227217361212386086215396867274498900874292154164446494748968808440712651733554036686640345181047696401149453683026950689062617394455133855342186130334913 : Int) * 826872998247 + (1 : Int) * 135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840) * (45194241997348384321619495163122269459396034509741886628104616763748572327538693356604468396717033371593042583878542263068168087866682586424486471254739811041280 : Int) = (-12879015409017796925481033137297964532980135200527104756444677097348534076180084998928976766512637063211937818442833132967930710141368817721863038430534509098731 : Int) * 135582725992045152964858485489366808378188103529225659884313850291245716982616080069813405190151100114779127751635626789204504263600047759273459413764219433123840 * 826872998247 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) + ((q11EdgeS000G025082F02LogUp - q11EdgeS000G025082F02LogDown) / q11EdgeS000G025082F02LogDown)) = N3.frac (-12879015409017796925481033137297964532980135200527104756444677097348534076180084998928976766512637063211937818442833132967930710141368817721863038430534509098731) (45194241997348384321619495163122269459396034509741886628104616763748572327538693356604468396717033371593042583878542263068168087866682586424486471254739811041280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45194241997348384321619495163122269459396034509741886628104616763748572327538693356604468396717033371593042583878542263068168087866682586424486471254739811041280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (862011756846397100860967543852277173221512499041402561723797164225551077414296977169122093138065974647389270474978299390185701138814594009866456437201305600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12879015409017796925481033137297964532980135200527104756444677097348534076180084998928976766512637063211937818442833132967930710141368817721863038430534509098731 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 45194241997348384321619495163122269459396034509741886628104616763748572327538693356604468396717033371593042583878542263068168087866682586424486471254739811041280) * (862011756846397100860967543852277173221512499041402561723797164225551077414296977169122093138065974647389270474978299390185701138814594009866456437201305600000000000000000000 : Int) = (2741857370014414263163354003180871621166220888034127657301055438861127724769112470505593527337295112331804622420735970188985183893871767156392046470729700400899900606440771329 : Int) * 45194241997348384321619495163122269459396034509741886628104616763748572327538693356604468396717033371593042583878542263068168087866682586424486471254739811041280 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) + ((q11EdgeS000G025082F02LogUp - q11EdgeS000G025082F02LogDown) / q11EdgeS000G025082F02LogDown)) + ((q11EdgeS000G025082F02LogK : Rat) * L2.hi)) = N3.frac (2741857370014414263163354003180871621166220888034127657301055438861127724769112470505593527337295112331804622420735970188985183893871767156392046470729700400899900606440771329) (862011756846397100860967543852277173221512499041402561723797164225551077414296977169122093138065974647389270474978299390185701138814594009866456437201305600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2586035270539191302582902631556831519664537497124207685171391492676653232242890931507366279414197923942167811424934898170557103416443782029599369311603916800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497288796879 : Int) * 2586035270539191302582902631556831519664537497124207685171391492676653232242890931507366279414197923942167811424934898170557103416443782029599369311603916800000000000000000000 ≤ (8225572109943630515618933436916246600119635141769670186928207018824865996372321134568919228056595572636889365867887792201189747754007777643307762752794836873535629838486950653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2320399603499305875782184956870218066880378796909734183808164373376325069062915239117964788417457257194600726240947288390076665319480271105817144933531352848183085414616137728 rfl
  have hInt115 : (8225572109943630515618933436916246600119635141769670186928207018824865996372321134568919228056595572636889365867887792201189747754007777643307762752794836873535629838486950653 : Int) * 1099511627776 < ((3497288796879 : Int)+1) * 2586035270539191302582902631556831519664537497124207685171391492676653232242890931507366279414197923942167811424934898170557103416443782029599369311603916800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265635667039885426800717674686613452784158700214473501363227119300328163179975692389401490996740666747567085183987609780480438096963510923782224378072563951816914585383862271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) + ((q11EdgeS000G025082F02LogK : Rat) * L2.lo))) = N3.frac (3497288796879) 1099511627776 := root129_rdn_cert (3497288796879 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (862011756846397100860967543852277173221512499041402561723797164225551077414296977169122093138065974647389270474978299390185701138814594009866456437201305600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497288796923 : Int)-1) * 862011756846397100860967543852277173221512499041402561723797164225551077414296977169122093138065974647389270474978299390185701138814594009866456437201305600000000000000000000 < (2741857370014414263163354003180871621166220888034127657301055438861127724769112470505593527337295112331804622420735970188985183893871767156392046470729700400899900606440771329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215245453609123201106325509009101287083497760757525533083806889222604366205622517881719836399896505776359940045632898765707935152546547108772319750588127824302033681780834303 rfl
  have hInt119 : (2741857370014414263163354003180871621166220888034127657301055438861127724769112470505593527337295112331804622420735970188985183893871767156392046470729700400899900606440771329 : Int) * 1099511627776 ≤ (3497288796923 : Int) * 862011756846397100860967543852277173221512499041402561723797164225551077414296977169122093138065974647389270474978299390185701138814594009866456437201305600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 646766303237273899754642034843175886138014738283877028639990275002946711208674459287402256738169468871029330429345400624477765986268046901094136686613177775697966318219165696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) + ((q11EdgeS000G025082F02LogUp - q11EdgeS000G025082F02LogDown) / q11EdgeS000G025082F02LogDown)) + ((q11EdgeS000G025082F02LogK : Rat) * L2.hi))) = N3.frac (3497288796923) 1099511627776 := root129_rup_cert (3497288796923 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082F02LogPositive.lo = N3.frac (3497288796879) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G025082F02LogPositive.hi = N3.frac (3497288796923) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497288796879 : Int) * 1099511627776 = (3497288796879 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) + ((q11EdgeS000G025082F02LogK : Rat) * L2.lo))) = q11EdgeS000G025082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497288796923 : Int) * 1099511627776 = (3497288796923 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082F02LogY * q11EdgeS000G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F02LogY) * q11EdgeS000G025082F02LogP6) / ((1 : Rat) - (q11EdgeS000G025082F02LogY ^ 2))))) + ((q11EdgeS000G025082F02LogUp - q11EdgeS000G025082F02LogDown) / q11EdgeS000G025082F02LogDown)) + ((q11EdgeS000G025082F02LogK : Rat) * L2.hi))) = q11EdgeS000G025082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082F02LogValue : QI := ⟨((3497288796879 : Rat) / 1099511627776), ((3497288796923 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082F02LogValue_exact : logI q11EdgeS000G025082F02LogArgument = q11EdgeS000G025082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082F02LogArgument q11EdgeS000G025082F02LogK q11EdgeS000G025082F02LogPositive q11EdgeS000G025082F02LogValue q11EdgeS000G025082F02LogK_exact q11EdgeS000G025082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F02LogArgument = N3.frac (602089771122801719578629398644909909819921001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (602089771122801719578629398644909909819921001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602089771122801719578629398644909909819921000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F02LogPositive.lo = N3.frac (3497288796879) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082F02LogPositive.hi = N3.frac (3497288796923) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082F02LogValue.lo = N3.frac (3497288796879) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082F02LogValue.hi = N3.frac (3497288796923) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497288796879 : Int) * 1099511627776 = (3497288796879 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082F02LogPositive.lo = q11EdgeS000G025082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497288796923 : Int) * 1099511627776 = (3497288796923 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082F02LogPositive.hi = q11EdgeS000G025082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082F02AtanMagnitude : Rat := ((24536495436469030320749 : Rat) / 223970576050000000000)
def q11EdgeS000G025082F02AtanReduced : Rat := ((223970576050000000000 : Rat) / 24536495436469030320749)
def q11EdgeS000G025082F02AtanRatio : Rat := ((223970576050000000000 : Rat) / 24536495436469030320749)
def q11EdgeS000G025082F02AtanDown : Rat := ((5018203461 : Rat) / 549755813888)
def q11EdgeS000G025082F02AtanUp : Rat := ((10036406923 : Rat) / 1099511627776)
def q11EdgeS000G025082F02AtanIndex : Nat := 0
theorem q11EdgeS000G025082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082F02AtanArgument = q11EdgeS000G025082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082F02AtanArgument = N3.frac (24536495436469030320749) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (24536495436469030320749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24536495436469030320749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082F02AtanMagnitude = N3.frac (24536495436469030320749) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24536495436469030320749 : Int) * 223970576050000000000 = (24536495436469030320749 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082F02AtanArgument = q11EdgeS000G025082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082F02AtanMagnitude = q11EdgeS000G025082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G025082F02AtanMagnitude = N3.frac (24536495436469030320749) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (24536495436469030320749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24312524860419030320748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (24536495436469030320749 : Int) = (223970576050000000000 : Int) * 1 * (24536495436469030320749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082F02AtanMagnitude) = N3.frac (223970576050000000000) (24536495436469030320749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082F02AtanReduced = N3.frac (223970576050000000000) (24536495436469030320749) := rfl
  have hInt14 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 24536495436469030320749 = (223970576050000000000 : Int) * 24536495436469030320749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082F02AtanMagnitude) = q11EdgeS000G025082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082F02AtanIndex_exact : atIdx q11EdgeS000G025082F02AtanReduced = q11EdgeS000G025082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G025082F02AtanReduced = N3.frac (223970576050000000000) (24536495436469030320749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24536495436469030320749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24536495436469030320748 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 24536495436469030320749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22744730828069030320748 rfl
  have hBridge13 : q11EdgeS000G025082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082F02AtanIndex]
theorem q11EdgeS000G025082F02AtanRatio_exact : (q11EdgeS000G025082F02AtanReduced - (q11EdgeS000G025082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082F02AtanReduced * ((q11EdgeS000G025082F02AtanIndex : Rat) / 4)) = q11EdgeS000G025082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G025082F02AtanReduced = N3.frac (223970576050000000000) (24536495436469030320749) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 24536495436469030320749) * (24536495436469030320749 : Int) = (223970576050000000000 : Int) * 24536495436469030320749 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082F02AtanReduced - ((q11EdgeS000G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (24536495436469030320749) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24536495436469030320749 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082F02AtanReduced * ((q11EdgeS000G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082F02AtanReduced * ((q11EdgeS000G025082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (24536495436469030320749 : Int) = (223970576050000000000 : Int) * 24536495436469030320749 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F02AtanReduced - ((q11EdgeS000G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F02AtanReduced * ((q11EdgeS000G025082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (24536495436469030320749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082F02AtanRatio = N3.frac (223970576050000000000) (24536495436469030320749) := rfl
  have hInt35 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24536495436469030320749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 24536495436469030320749 = (223970576050000000000 : Int) * 24536495436469030320749 := rfl
  have hBridge38 : ((q11EdgeS000G025082F02AtanReduced - ((q11EdgeS000G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F02AtanReduced * ((q11EdgeS000G025082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082F02AtanDown_exact : rdn q11EdgeS000G025082F02AtanRatio = q11EdgeS000G025082F02AtanDown := by
  have hBridge1 : q11EdgeS000G025082F02AtanRatio = N3.frac (223970576050000000000) (24536495436469030320749) := rfl
  have hInt2 : 0 < (24536495436469030320749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10036406922 : Int) * 24536495436469030320749 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6464713215006856175422 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((10036406922 : Int)+1) * 24536495436469030320749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18071782221462174145326 rfl
  have hBridge5 : (rdn q11EdgeS000G025082F02AtanRatio) = N3.frac (10036406922) 1099511627776 := root129_rdn_cert (10036406922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10036406922 : Int) * 549755813888 = (5018203461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082F02AtanRatio) = q11EdgeS000G025082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082F02AtanUp_exact : rup q11EdgeS000G025082F02AtanRatio = q11EdgeS000G025082F02AtanUp := by
  have hBridge1 : q11EdgeS000G025082F02AtanRatio = N3.frac (223970576050000000000) (24536495436469030320749) := rfl
  have hInt2 : 0 < (24536495436469030320749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10036406923 : Int)-1) * 24536495436469030320749 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6464713215006856175421 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (10036406923 : Int) * 24536495436469030320749 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18071782221462174145327 rfl
  have hBridge5 : (rup q11EdgeS000G025082F02AtanRatio) = N3.frac (10036406923) 1099511627776 := root129_rup_cert (10036406923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F02AtanUp = N3.frac (10036406923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10036406923 : Int) * 1099511627776 = (10036406923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082F02AtanRatio) = q11EdgeS000G025082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082F02AtanH0 : Rat := ((970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G025082F02AtanH1 : Rat := ((3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G025082F02AtanH2 : Rat := ((2125611369022195908680481458536446371428675789885872483291428983424563013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G025082F02AtanH3 : Rat := ((1004717264599698124735191602401545285861958924311 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G025082F02AtanH4 : Rat := ((3324319362646446299035295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G025082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F02AtanP1 : Rat := ((25182365975992378521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G025082F02AtanP2 : Rat := ((634151556148818578829087261078942147441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G025082F02AtanP3 : Rat := ((15969436571184629399334275420856026050641133192497063514761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G025082F02AtanP4 : Rat := ((402148196165968202674495658750688062418134655128253896400865560844596582848481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G025082F02AtanP5 : Rat := ((10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G025082F02AtanP6 : Rat := ((255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G025082F02AtanH6_exact : hsum (-q11EdgeS000G025082F02AtanDown ^ 2) 6 0 = q11EdgeS000G025082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge8 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (-25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082F02AtanH5_exact : hsum (-q11EdgeS000G025082F02AtanDown ^ 2) 5 1 = q11EdgeS000G025082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge8 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (-25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-25182365975992378521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH6)) = q11EdgeS000G025082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F02AtanDown ^ 2) 5 0 q11EdgeS000G025082F02AtanH6 q11EdgeS000G025082F02AtanH5 q11EdgeS000G025082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3e96c95bf838ab58 : q11EdgeS000G025082F02AtanH4 = N3.frac (3324319362646446299035295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanH4_exact : hsum (-q11EdgeS000G025082F02AtanDown ^ 2) 4 2 = q11EdgeS000G025082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge8 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (-25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F02AtanH4 = N3.frac (3324319362646446299035295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3e96c95bf838ab58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25182365975992378521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-25182365975992378521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH5) = N3.frac (-25182365975992378521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-25182365975992378521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324319362646446299035295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH5)) = N3.frac (3324319362646446299035295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324319362646446299035295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324319362646446299035295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH5)) = q11EdgeS000G025082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F02AtanDown ^ 2) 4 1 q11EdgeS000G025082F02AtanH5 q11EdgeS000G025082F02AtanH4 q11EdgeS000G025082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2866701a6a87ed7a : q11EdgeS000G025082F02AtanH3 = N3.frac (1004717264599698124735191602401545285861958924311) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanH3_exact : hsum (-q11EdgeS000G025082F02AtanDown ^ 2) 3 3 = q11EdgeS000G025082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge8 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (-25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F02AtanH3 = N3.frac (1004717264599698124735191602401545285861958924311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2866701a6a87ed7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F02AtanH4 = N3.frac (3324319362646446299035295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3e96c95bf838ab58
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-25182365975992378521 : Int) * (3324319362646446299035295 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-9301580756804504263102870128470021642099855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH4) = N3.frac (-9301580756804504263102870128470021642099855) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-9301580756804504263102870128470021642099855 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004717264599698124735191602401545285861958924311 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH4)) = N3.frac (1004717264599698124735191602401545285861958924311) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004717264599698124735191602401545285861958924311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004717264599698124735191602401545285861958924311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH4)) = q11EdgeS000G025082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F02AtanDown ^ 2) 3 2 q11EdgeS000G025082F02AtanH4 q11EdgeS000G025082F02AtanH3 q11EdgeS000G025082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b21edaca1dbd107f : q11EdgeS000G025082F02AtanH2 = N3.frac (2125611369022195908680481458536446371428675789885872483291428983424563013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanH2_exact : hsum (-q11EdgeS000G025082F02AtanDown ^ 2) 2 4 = q11EdgeS000G025082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge8 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (-25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F02AtanH2 = N3.frac (2125611369022195908680481458536446371428675789885872483291428983424563013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b21edaca1dbd107f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F02AtanH3 = N3.frac (1004717264599698124735191602401545285861958924311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2866701a6a87ed7a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-25182365975992378521 : Int) * (1004717264599698124735191602401545285861958924311 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-25301157859547569884669408975493585253154708521315139725695501124031 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH3) = N3.frac (-25301157859547569884669408975493585253154708521315139725695501124031) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-25301157859547569884669408975493585253154708521315139725695501124031 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125611369022195908680481458536446371428675789885872483291428983424563013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH3)) = N3.frac (2125611369022195908680481458536446371428675789885872483291428983424563013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125611369022195908680481458536446371428675789885872483291428983424563013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125611369022195908680481458536446371428675789885872483291428983424563013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH3)) = q11EdgeS000G025082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F02AtanDown ^ 2) 2 3 q11EdgeS000G025082F02AtanH3 q11EdgeS000G025082F02AtanH2 q11EdgeS000G025082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4e07ff60dde71c7 : q11EdgeS000G025082F02AtanH1 = N3.frac (3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanH1_exact : hsum (-q11EdgeS000G025082F02AtanDown ^ 2) 1 5 = q11EdgeS000G025082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge8 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (-25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F02AtanH1 = N3.frac (3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4e07ff60dde71c7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F02AtanH2 = N3.frac (2125611369022195908680481458536446371428675789885872483291428983424563013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b21edaca1dbd107f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-25182365975992378521 : Int) * (2125611369022195908680481458536446371428675789885872483291428983424563013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-53527923417447126337150595420095167652668018825202450293782286135082900104362084032912243773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH2) = N3.frac (-53527923417447126337150595420095167652668018825202450293782286135082900104362084032912243773) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-53527923417447126337150595420095167652668018825202450293782286135082900104362084032912243773 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH2)) = N3.frac (3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH2)) = q11EdgeS000G025082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F02AtanDown ^ 2) 1 4 q11EdgeS000G025082F02AtanH2 q11EdgeS000G025082F02AtanH1 q11EdgeS000G025082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7ae8782ce4ebf820 : q11EdgeS000G025082F02AtanH0 = N3.frac (970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanH0_exact : hsum (-q11EdgeS000G025082F02AtanDown ^ 2) 0 6 = q11EdgeS000G025082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge8 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (-25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F02AtanH0 = N3.frac (970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7ae8782ce4ebf820
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F02AtanH1 = N3.frac (3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e4e07ff60dde71c7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-25182365975992378521 : Int) * (3212163669470178837222876661007792699348765594018959222452286696155479885774478365930871589325641 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-26963293699794886686388393882624328723383363680509342630587713919115810083307620680227101897819056749840291334318987 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH1) = N3.frac (-26963293699794886686388393882624328723383363680509342630587713919115810083307620680227101897819056749840291334318987) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-26963293699794886686388393882624328723383363680509342630587713919115810083307620680227101897819056749840291334318987 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH1)) = N3.frac (970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F02AtanDown ^ 2)) * q11EdgeS000G025082F02AtanH1)) = q11EdgeS000G025082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F02AtanDown ^ 2) 0 5 q11EdgeS000G025082F02AtanH1 q11EdgeS000G025082F02AtanH0 q11EdgeS000G025082F02AtanH1_exact hBridge33
theorem q11EdgeS000G025082F02AtanP0_exact : (q11EdgeS000G025082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_19eb3cb8e114378d : q11EdgeS000G025082F02AtanP1 = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanP1_exact : (q11EdgeS000G025082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G025082F02AtanP1 = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_19eb3cb8e114378d
  have hBridge2 : q11EdgeS000G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge10 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (25182365975992378521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F02AtanP0 * (q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25182365975992378521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (25182365975992378521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F02AtanP0 * (q11EdgeS000G025082F02AtanDown ^ 2)) = q11EdgeS000G025082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02AtanDown ^ 2) 0 q11EdgeS000G025082F02AtanP0 q11EdgeS000G025082F02AtanP1 q11EdgeS000G025082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_39a3e2bb2cf31d72 : q11EdgeS000G025082F02AtanP2 = N3.frac (634151556148818578829087261078942147441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanP2_exact : (q11EdgeS000G025082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G025082F02AtanP2 = N3.frac (634151556148818578829087261078942147441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_39a3e2bb2cf31d72
  have hBridge2 : q11EdgeS000G025082F02AtanP1 = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_19eb3cb8e114378d
  have hBridge3 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge10 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25182365975992378521 : Int) * (25182365975992378521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (634151556148818578829087261078942147441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F02AtanP1 * (q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (634151556148818578829087261078942147441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634151556148818578829087261078942147441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (634151556148818578829087261078942147441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F02AtanP1 * (q11EdgeS000G025082F02AtanDown ^ 2)) = q11EdgeS000G025082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02AtanDown ^ 2) 1 q11EdgeS000G025082F02AtanP1 q11EdgeS000G025082F02AtanP2 q11EdgeS000G025082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e70c4f0222b4329a : q11EdgeS000G025082F02AtanP3 = N3.frac (15969436571184629399334275420856026050641133192497063514761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanP3_exact : (q11EdgeS000G025082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G025082F02AtanP3 = N3.frac (15969436571184629399334275420856026050641133192497063514761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e70c4f0222b4329a
  have hBridge2 : q11EdgeS000G025082F02AtanP2 = N3.frac (634151556148818578829087261078942147441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_39a3e2bb2cf31d72
  have hBridge3 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge10 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634151556148818578829087261078942147441 : Int) * (25182365975992378521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (15969436571184629399334275420856026050641133192497063514761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F02AtanP2 * (q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (15969436571184629399334275420856026050641133192497063514761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15969436571184629399334275420856026050641133192497063514761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (15969436571184629399334275420856026050641133192497063514761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F02AtanP2 * (q11EdgeS000G025082F02AtanDown ^ 2)) = q11EdgeS000G025082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02AtanDown ^ 2) 2 q11EdgeS000G025082F02AtanP2 q11EdgeS000G025082F02AtanP3 q11EdgeS000G025082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_66f2fdd06f79c94c : q11EdgeS000G025082F02AtanP4 = N3.frac (402148196165968202674495658750688062418134655128253896400865560844596582848481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanP4_exact : (q11EdgeS000G025082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G025082F02AtanP4 = N3.frac (402148196165968202674495658750688062418134655128253896400865560844596582848481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66f2fdd06f79c94c
  have hBridge2 : q11EdgeS000G025082F02AtanP3 = N3.frac (15969436571184629399334275420856026050641133192497063514761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e70c4f0222b4329a
  have hBridge3 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge10 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15969436571184629399334275420856026050641133192497063514761 : Int) * (25182365975992378521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (402148196165968202674495658750688062418134655128253896400865560844596582848481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F02AtanP3 * (q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (402148196165968202674495658750688062418134655128253896400865560844596582848481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402148196165968202674495658750688062418134655128253896400865560844596582848481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (402148196165968202674495658750688062418134655128253896400865560844596582848481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F02AtanP3 * (q11EdgeS000G025082F02AtanDown ^ 2)) = q11EdgeS000G025082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02AtanDown ^ 2) 3 q11EdgeS000G025082F02AtanP3 q11EdgeS000G025082F02AtanP4 q11EdgeS000G025082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_79e5b4d3e922c2cc : q11EdgeS000G025082F02AtanP5 = N3.frac (10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanP5_exact : (q11EdgeS000G025082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G025082F02AtanP5 = N3.frac (10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_79e5b4d3e922c2cc
  have hBridge2 : q11EdgeS000G025082F02AtanP4 = N3.frac (402148196165968202674495658750688062418134655128253896400865560844596582848481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66f2fdd06f79c94c
  have hBridge3 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge10 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (402148196165968202674495658750688062418134655128253896400865560844596582848481 : Int) * (25182365975992378521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F02AtanP4 * (q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F02AtanP4 * (q11EdgeS000G025082F02AtanDown ^ 2)) = q11EdgeS000G025082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02AtanDown ^ 2) 4 q11EdgeS000G025082F02AtanP4 q11EdgeS000G025082F02AtanP5 q11EdgeS000G025082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5e61ddf87a31418c : q11EdgeS000G025082F02AtanP6 = N3.frac (255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanP6_exact : (q11EdgeS000G025082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G025082F02AtanP6 = N3.frac (255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e61ddf87a31418c
  have hBridge2 : q11EdgeS000G025082F02AtanP5 = N3.frac (10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_79e5b4d3e922c2cc
  have hBridge3 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5018203461 : Int) * (5018203461 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (25182365975992378521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F02AtanDown ^ 2) = (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanDown) := pow_two q11EdgeS000G025082F02AtanDown
  have hBridge10 : (q11EdgeS000G025082F02AtanDown ^ 2) = N3.frac (25182365975992378521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10127043052436586352096124872711682317129038889384964334521353526985039438915652782562804541876601 : Int) * (25182365975992378521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F02AtanP5 * (q11EdgeS000G025082F02AtanDown ^ 2)) = N3.frac (255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F02AtanP5 * (q11EdgeS000G025082F02AtanDown ^ 2)) = q11EdgeS000G025082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F02AtanDown ^ 2) 5 q11EdgeS000G025082F02AtanP5 q11EdgeS000G025082F02AtanP6 q11EdgeS000G025082F02AtanP5_exact hBridge19
def q11EdgeS000G025082F02AtanSeries : QI := ⟨((19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Rat) / (5005 * 2 ^ 507)), ((19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G025082F02AtanShifted : QI := ⟨((19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Rat) / (5005 * 2 ^ 507)), ((19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G025082F02AtanPositive : QI := ⟨((62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719 : Rat) / (95462799072265625 * 2 ^ 507)), ((62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G025082F02AtanValue : QI := ⟨((1717072697991 : Rat) / 1099511627776), ((1717072697993 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_39b48dac74c0e203 : q11EdgeS000G025082F02AtanSeries.lo = N3.frac (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0bd20fb3a1965d1 : q11EdgeS000G025082F02AtanSeries.hi = N3.frac (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanSeries_exact : atser q11EdgeS000G025082F02AtanRatio = q11EdgeS000G025082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082F02AtanRatio q11EdgeS000G025082F02AtanDown q11EdgeS000G025082F02AtanUp q11EdgeS000G025082F02AtanH0 q11EdgeS000G025082F02AtanP6 q11EdgeS000G025082F02AtanSeries
    q11EdgeS000G025082F02AtanDown_exact q11EdgeS000G025082F02AtanUp_exact q11EdgeS000G025082F02AtanH0_exact q11EdgeS000G025082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F02AtanDown = N3.frac (5018203461) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G025082F02AtanUp = N3.frac (10036406923) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082F02AtanH0 = N3.frac (970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7ae8782ce4ebf820
  have hBridge7 : q11EdgeS000G025082F02AtanP6 = N3.frac (255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5e61ddf87a31418c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5018203461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5018203461 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5018203461 : Int) * (970838469385460172903869159673656019828441392260588096555615361766695468639607961844567293418466502332725473389825627253 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (4871864967142058782743854637365502269226569220877741800030791187402398275260297635811563535879951123318647544127686364867500522633 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanH0) = N3.frac (4871864967142058782743854637365502269226569220877741800030791187402398275260297635811563535879951123318647544127686364867500522633) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5018203461 : Int) * (255022904401089093004655169934307812418892401169794083113438384474824351556610172554041427748037990231930558864887121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1279756821499817418685311462875886606919824629336861116537178156581812228348461905338497902262585678541358123207440781976525781 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanP6) = N3.frac (1279756821499817418685311462875886606919824629336861116537178156581812228348461905338497902262585678541358123207440781976525781) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1279756821499817418685311462875886606919824629336861116537178156581812228348461905338497902262585678541358123207440781976525781 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1279756821499817418685311462875886606919824629336861116537178156581812228348461905338497902262585678541358123207440781976525781 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanP6) / (13 : Rat)) = N3.frac (1279756821499817418685311462875886606919824629336861116537178156581812228348461905338497902262585678541358123207440781976525781) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4871864967142058782743854637365502269226569220877741800030791187402398275260297635811563535879951123318647544127686364867500522633 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1279756821499817418685311462875886606919824629336861116537178156581812228348461905338497902262585678541358123207440781976525781 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanH0) - ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanP6) / (13 : Rat))) = N3.frac (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4871864967142058782743854637365502269226569220877741800030791187402398275260297635811563535879951123318647544127686364867500522633 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1279756821499817418685311462875886606919824629336861116537178156581812228348461905338497902262585678541358123207440781976525781 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (19141600882475538503754940727796886065220340029286551462807376830737334756751086407941025829971874447494384335354260219310100324343051423720724779654290261 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanH0) + ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanP6) / (13 : Rat))) = N3.frac (19141600882475538503754940727796886065220340029286551462807376830737334756751086407941025829971874447494384335354260219310100324343051423720724779654290261) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10036406923 : Int) * 549755813888 - (5018203461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G025082F02AtanUp - q11EdgeS000G025082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((19141600882475538503754940727796886065220340029286551462807376830737334756751086407941025829971874447494384335354260219310100324343051423720724779654290261 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanH0) + ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F02AtanUp - q11EdgeS000G025082F02AtanDown)) = N3.frac (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082F02AtanSeries.lo = N3.frac (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39b48dac74c0e203
  have hBridge52 : q11EdgeS000G025082F02AtanSeries.hi = N3.frac (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0bd20fb3a1965d1
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanH0) - ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanP6) / (13 : Rat))) = q11EdgeS000G025082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanH0) + ((q11EdgeS000G025082F02AtanDown * q11EdgeS000G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F02AtanUp - q11EdgeS000G025082F02AtanDown)) = q11EdgeS000G025082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4ef61042592b03ce : q11EdgeS000G025082F02AtanShifted.lo = N3.frac (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdebd7b0ff2f192d : q11EdgeS000G025082F02AtanShifted.hi = N3.frac (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanShifted_exact : atanS q11EdgeS000G025082F02AtanReduced = q11EdgeS000G025082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082F02AtanReduced q11EdgeS000G025082F02AtanRatio q11EdgeS000G025082F02AtanIndex q11EdgeS000G025082F02AtanSeries q11EdgeS000G025082F02AtanShifted
    q11EdgeS000G025082F02AtanIndex_exact q11EdgeS000G025082F02AtanRatio_exact q11EdgeS000G025082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F02AtanSeries.lo = N3.frac (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_39b48dac74c0e203
  have hBridge5 : q11EdgeS000G025082F02AtanSeries.hi = N3.frac (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0bd20fb3a1965d1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082F02AtanSeries.lo) = N3.frac (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082F02AtanSeries.hi) = N3.frac (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082F02AtanShifted.lo = N3.frac (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ef61042592b03ce
  have hBridge17 : q11EdgeS000G025082F02AtanShifted.hi = N3.frac (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cdebd7b0ff2f192d
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082F02AtanSeries.lo) = q11EdgeS000G025082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082F02AtanSeries.hi) = q11EdgeS000G025082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_42a1bd0dba0eaf6f : q11EdgeS000G025082F02AtanPositive.lo = N3.frac (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cb65cf97c98c484 : q11EdgeS000G025082F02AtanPositive.hi = N3.frac (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F02AtanPositive_exact : atanP q11EdgeS000G025082F02AtanMagnitude = q11EdgeS000G025082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082F02AtanMagnitude q11EdgeS000G025082F02AtanReduced q11EdgeS000G025082F02AtanShifted q11EdgeS000G025082F02AtanPositive
    q11EdgeS000G025082F02AtanReduced_exact q11EdgeS000G025082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F02AtanMagnitude = N3.frac (24536495436469030320749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (24536495436469030320749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24312524860419030320748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082F02AtanShifted.lo = N3.frac (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4ef61042592b03ce
  have hBridge24 : q11EdgeS000G025082F02AtanShifted.hi = N3.frac (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cdebd7b0ff2f192d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (19141600884382807973277833930685667087573220566429097080976100049737588734158921558428443667948208925745455785019169129254270264234618454760133699082754901 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F02AtanShifted.hi) = N3.frac (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (19141600882475538503754939742384133510360927641596725048374689502472370167368026674313845261976458619178717224710875477119127847497296553991322657729438891 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F02AtanShifted.lo) = N3.frac (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082F02AtanPositive.lo = N3.frac (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42a1bd0dba0eaf6f
  have hBridge46 : q11EdgeS000G025082F02AtanPositive.hi = N3.frac (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cb65cf97c98c484
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F02AtanShifted.hi) = q11EdgeS000G025082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F02AtanShifted.lo) = q11EdgeS000G025082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082F02AtanValue_exact : atanI q11EdgeS000G025082F02AtanArgument = q11EdgeS000G025082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082F02AtanArgument q11EdgeS000G025082F02AtanMagnitude q11EdgeS000G025082F02AtanPositive q11EdgeS000G025082F02AtanValue
    q11EdgeS000G025082F02AtanMagnitude_exact q11EdgeS000G025082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F02AtanArgument = N3.frac (24536495436469030320749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (24536495436469030320749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24536495436469030320749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F02AtanPositive.lo = N3.frac (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_42a1bd0dba0eaf6f
  have hBridge10 : q11EdgeS000G025082F02AtanPositive.hi = N3.frac (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cb65cf97c98c484
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1717072697991 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9676221547452701825157489071927570290293676967389610642177866803791579284712987310887402022882756581451541969569814656520784457692425761294741049554611749133473697234944 rfl
  have hInt13 : (62464148213005046417672685704319294868218135869206331296216279088535969328878164972333186721895688225579234727673169112060981249089443452683028379738876203737599473014719 : Int) * 1099511627776 < ((1717072697991 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 30322118278036043437088639913966310952001961314948131719550339488496383730436905626590056014449153346625088533502544121314011365091159180677693717498188250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G025082F02AtanPositive.lo) = N3.frac (1717072697991) 1099511627776 := root129_rdn_cert (1717072697991 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1717072697993 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9676221767345921140064427921513080763153812949767553134823495863053657674301396386808343636311166115319210263155393220632984467965068468891123587141383023354471207927807 rfl
  have hInt17 : (62464148213041424696023672547113988914529295807288273618698993900798511361128832044522520335913464788093898983197740146460411765205294327015943414176458145361829322631233 : Int) * 1099511627776 ≤ (1717072697993 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 30322118058142824122181701064380800479141825332570189226904710429234305340848496550669114401020743812757420239916965557201811354818516473081311179911416976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G025082F02AtanPositive.hi) = N3.frac (1717072697993) 1099511627776 := root129_rup_cert (1717072697993 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082F02AtanValue.lo = N3.frac (1717072697991) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G025082F02AtanValue.hi = N3.frac (1717072697993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717072697991 : Int) * 1099511627776 = (1717072697991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082F02AtanPositive.lo) = q11EdgeS000G025082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717072697993 : Int) * 1099511627776 = (1717072697993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082F02AtanPositive.hi) = q11EdgeS000G025082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082F02 : EV := ⟨⟨((815288903111 : Rat) / 274877906944), ((3261155612553 : Rat) / 1099511627776)⟩, ⟨((3497288796879 : Rat) / 2199023255552), ((3497288796923 : Rat) / 2199023255552)⟩, ⟨((1717072697991 : Rat) / 1099511627776), ((1717072697993 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G025082F02AtU_exact : edge q11EdgeS000G025082F02U q11EdgeS000G025082Y = q11EdgeS000G025082F02 := by
  refine q11Edge082_exact q11EdgeS000G025082F02U q11EdgeS000G025082Y q11EdgeS000G025082F02LogArgument q11EdgeS000G025082F02AtanArgument q11EdgeS000G025082F02LogValue q11EdgeS000G025082F02AtanValue q11EdgeS000G025082F02
    q11EdgeS000G025082F02LogArgument_exact q11EdgeS000G025082F02AtanArgument_exact q11EdgeS000G025082F02LogValue_exact q11EdgeS000G025082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F02U = N3.frac (24536495436469030320749) (5001913114507205005000) := rfl
  have hBridge5 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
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
  have hInt17 : 0 < (5001913114507205005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001913114507205004999 rfl
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (24536495436469030320749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24536495436469030320749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082F02LogValue.lo = N3.frac (3497288796879) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082F02LogValue.hi = N3.frac (3497288796923) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497288796879 : Int) * (2199023255552 : Int) = (3497288796879 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.lo) = N3.frac (3497288796879) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497288796923 : Int) * (2199023255552 : Int) = (3497288796923 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.hi) = N3.frac (3497288796923) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082F02AtanValue.lo = N3.frac (1717072697991) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G025082F02AtanValue.hi = N3.frac (1717072697993) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497288796879 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298265541327 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298265541327) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24536495436469030320749 : Int) * (1298265541327 : Int) * (10999323261051877710255368437760000 : Int) = (31854886530094930786837976925093923 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.lo) - (1 : Rat))) = N3.frac (31854886530094930786837976925093923) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (1717072697991 : Int) * (8593221297696779461137006592 : Int) = (600896502013706168305546875 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082F02AtanValue.lo) = N3.frac (600896502013706168305546875) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31854886530094930786837976925093923 : Int) * 8593221297696779461137006592 + (600896502013706168305546875 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (32624034052672474682269076925093923 : Int) * 10999323261051877710255368437760000 * 8593221297696779461137006592 := rfl
  have hBridge57 : ((q11EdgeS000G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F02AtanValue.lo)) = N3.frac (32624034052672474682269076925093923) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497288796923 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298265541371 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298265541371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24536495436469030320749 : Int) * (1298265541371 : Int) * (10999323261051877710255368437760000 : Int) = (31854886531174536586042614259206879 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.hi) - (1 : Rat))) = N3.frac (31854886531174536586042614259206879) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (1717072697993 : Int) * (8593221297696779461137006592 : Int) = (600896502014406076355703125 : Int) * 1000382622901441001 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082F02AtanValue.hi) = N3.frac (600896502014406076355703125) (8593221297696779461137006592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8593221297696779461137006592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31854886531174536586042614259206879 : Int) * 8593221297696779461137006592 + (600896502014406076355703125 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (32624034053752976363777914259206879 : Int) * 10999323261051877710255368437760000 * 8593221297696779461137006592 := rfl
  have hBridge77 : ((q11EdgeS000G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F02AtanValue.hi)) = N3.frac (32624034053752976363777914259206879) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3261155612444 : Int) * 10999323261051877710255368437760000 ≤ (32624034052672474682269076925093923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8395215047782737856899803930165248 rfl
  have hInt80 : (32624034052672474682269076925093923 : Int) * 1099511627776 < ((3261155612444 : Int)+1) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2604108213269139853355564507594751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F02AtanValue.lo))) = N3.frac (3261155612444) 1099511627776 := root129_rdn_cert (3261155612444 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3261155612553 : Int)-1) * 10999323261051877710255368437760000 < (32624034053752976363777914259206879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8492465504666802109056637263151103 rfl
  have hInt84 : (32624034053752976363777914259206879 : Int) * 1099511627776 ≤ (3261155612553 : Int) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2506857756385075601198731174608896 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F02AtanValue.hi))) = N3.frac (3261155612553) 1099511627776 := root129_rup_cert (3261155612553 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082F02.g.lo = N3.frac (815288903111) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3261155612444 : Int) * 274877906944 = (815288903111 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F02AtanValue.lo))) = q11EdgeS000G025082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082F02.g.hi = N3.frac (3261155612553) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3261155612553 : Int) * 1099511627776 = (3261155612553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F02AtanValue.hi))) = q11EdgeS000G025082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082F02.l.lo = N3.frac (3497288796879) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497288796879 : Int) * 2199023255552 = (3497288796879 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.lo) = q11EdgeS000G025082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082F02.l.hi = N3.frac (3497288796923) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497288796923 : Int) * 2199023255552 = (3497288796923 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F02LogValue.hi) = q11EdgeS000G025082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082F02.a.lo = N3.frac (1717072697991) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717072697991 : Int) * 1099511627776 = (1717072697991 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G025082F02AtanValue.lo = q11EdgeS000G025082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082F02.a.hi = N3.frac (1717072697993) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717072697993 : Int) * 1099511627776 = (1717072697993 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G025082F02AtanValue.hi = q11EdgeS000G025082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082F02_exact : edge (q11EdgeS000G025082X + frequencyEdge 2) q11EdgeS000G025082Y = q11EdgeS000G025082F02 := by
  rw [q11EdgeS000G025082F02U_exact]
  exact q11EdgeS000G025082F02AtU_exact

end Li2Lean.P0.Q11Data
end
