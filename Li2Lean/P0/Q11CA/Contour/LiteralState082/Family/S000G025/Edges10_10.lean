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
def q11EdgeS000G025082F01U : Rat := ((19534582321961825315749 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082F01LogArgument : Rat := ((381650069312439627493368924484873663547431001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082F01AtanArgument : Rat := ((19534582321961825315749 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082F01U_exact : q11EdgeS000G025082X + frequencyEdge 1 = q11EdgeS000G025082F01U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 2 + (3 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (19534582321961825315749 : Int) * 5001913114507205005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G025082X + frequencyEdge 1) = N3.frac (19534582321961825315749) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082F01U = N3.frac (19534582321961825315749) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19534582321961825315749 : Int) * 5001913114507205005000 = (19534582321961825315749 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X + frequencyEdge 1) = q11EdgeS000G025082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082F01LogArgument_exact : q11EdgeS000G025082F01U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082F01LogArgument := by
  have hBridge1 : q11EdgeS000G025082F01U = N3.frac (19534582321961825315749) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19534582321961825315749 : Int) * (19534582321961825315749 : Int) * (25019134805079167728249128057097050025000000 : Int) = (381599906493503458659766424484873663547431001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082F01U * q11EdgeS000G025082F01U) = N3.frac (381599906493503458659766424484873663547431001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01U ^ 2) = (q11EdgeS000G025082F01U * q11EdgeS000G025082F01U) := pow_two q11EdgeS000G025082F01U
  have hBridge8 : (q11EdgeS000G025082F01U ^ 2) = N3.frac (381599906493503458659766424484873663547431001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381599906493503458659766424484873663547431001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (381650069312439627493368924484873663547431001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082F01U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (381650069312439627493368924484873663547431001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082F01LogArgument = N3.frac (381650069312439627493368924484873663547431001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (381650069312439627493368924484873663547431001 : Int) * 25019134805079167728249128057097050025000000 = (381650069312439627493368924484873663547431001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082F01U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082F01AtanArgument_exact : q11EdgeS000G025082F01U / q11EdgeS000G025082Y = q11EdgeS000G025082F01AtanArgument := by
  have hBridge1 : q11EdgeS000G025082F01U = N3.frac (19534582321961825315749) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19534582321961825315749 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (19534582321961825315749 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082F01U / q11EdgeS000G025082Y) = N3.frac (19534582321961825315749) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082F01AtanArgument = N3.frac (19534582321961825315749) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19534582321961825315749 : Int) * 223970576050000000000 = (19534582321961825315749 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082F01U / q11EdgeS000G025082Y) = q11EdgeS000G025082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082F01LogK : Int := 4
def q11EdgeS000G025082F01LogDown : Rat := ((524134692581 : Rat) / 549755813888)
def q11EdgeS000G025082F01LogUp : Rat := ((1048269385163 : Rat) / 1099511627776)
def q11EdgeS000G025082F01LogY : Rat := ((-25621121307 : Rat) / 1073890506469)
theorem q11EdgeS000G025082F01LogK_exact : logRed q11EdgeS000G025082F01LogArgument = q11EdgeS000G025082F01LogK := by
  have hBridge1 : q11EdgeS000G025082F01LogArgument = N3.frac (381650069312439627493368924484873663547431001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4168995935098571216829200680000517511430999 : Int) * 381650069312439627493368924484873663547431001 + (63595228211913944077844507841215440085263509 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082F01LogArgument.num = (381650069312439627493368924484873663547431001 : Int) ∧ q11EdgeS000G025082F01LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (-4168995935098571216829200680000517511430999) (63595228211913944077844507841215440085263509) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 381650069312439627493368924484873663547431001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (381650069312439627493368924484873663547431001 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 381650069312439627493368924484873663547431001 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (381650069312439627493368924484873663547431001 : Int) * 1 * (400306156881266683651986048913552800400000000 : Int) = (381650069312439627493368924484873663547431001 : Int) * 25019134805079167728249128057097050025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082F01LogArgument / pow2z (4 : Int)) = N3.frac (381650069312439627493368924484873663547431001) (400306156881266683651986048913552800400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (400306156881266683651986048913552800400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400306156881266683651986048913552800399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (381650069312439627493368924484873663547431001 : Int) * 3 ≤ (4 : Int) * 400306156881266683651986048913552800400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456274419587747852127837422199590210957706997 rfl
  have hBridge42 : (q11EdgeS000G025082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (400306156881266683651986048913552800400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400306156881266683651986048913552800399999999 rfl
  have hInt45 : (2 : Int) * 400306156881266683651986048913552800400000000 ≤ (381650069312439627493368924484873663547431001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 344337894174785515176134675627515389842293003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G025082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 381650069312439627493368924484873663547431001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G025082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS000G025082F01LogDown_exact : rdn (q11EdgeS000G025082F01LogArgument / pow2z q11EdgeS000G025082F01LogK) = q11EdgeS000G025082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogArgument = N3.frac (381650069312439627493368924484873663547431001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400306156881266683651986048913552800400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381650069312439627493368924484873663547431001 : Int) * 1 * (400306156881266683651986048913552800400000000 : Int) = (381650069312439627493368924484873663547431001 : Int) * 25019134805079167728249128057097050025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F01LogArgument / pow2z q11EdgeS000G025082F01LogK) = N3.frac (381650069312439627493368924484873663547431001) (400306156881266683651986048913552800400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400306156881266683651986048913552800400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1048269385162 : Int) * 400306156881266683651986048913552800400000000 ≤ (381650069312439627493368924484873663547431001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55178043338976531646211932417106827755083776 rfl
  have hInt18 : (381650069312439627493368924484873663547431001 : Int) * 1099511627776 < ((1048269385162 : Int)+1) * 400306156881266683651986048913552800400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345128113542290152005774116496445972644916223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082F01LogArgument / pow2z q11EdgeS000G025082F01LogK)) = N3.frac (1048269385162) 1099511627776 := root129_rdn_cert (1048269385162 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F01LogDown = N3.frac (524134692581) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048269385162 : Int) * 549755813888 = (524134692581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082F01LogArgument / pow2z q11EdgeS000G025082F01LogK)) = q11EdgeS000G025082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F01LogUp_exact : rup (q11EdgeS000G025082F01LogArgument / pow2z q11EdgeS000G025082F01LogK) = q11EdgeS000G025082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS000G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogArgument = N3.frac (381650069312439627493368924484873663547431001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (400306156881266683651986048913552800400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (381650069312439627493368924484873663547431001 : Int) * 1 * (400306156881266683651986048913552800400000000 : Int) = (381650069312439627493368924484873663547431001 : Int) * 25019134805079167728249128057097050025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F01LogArgument / pow2z q11EdgeS000G025082F01LogK) = N3.frac (381650069312439627493368924484873663547431001) (400306156881266683651986048913552800400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (400306156881266683651986048913552800400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1048269385163 : Int)-1) * 400306156881266683651986048913552800400000000 < (381650069312439627493368924484873663547431001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55178043338976531646211932417106827755083775 rfl
  have hInt18 : (381650069312439627493368924484873663547431001 : Int) * 1099511627776 ≤ (1048269385163 : Int) * 400306156881266683651986048913552800400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345128113542290152005774116496445972644916224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082F01LogArgument / pow2z q11EdgeS000G025082F01LogK)) = N3.frac (1048269385163) 1099511627776 := root129_rup_cert (1048269385163 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F01LogUp = N3.frac (1048269385163) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1048269385163 : Int) * 1099511627776 = (1048269385163 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082F01LogArgument / pow2z q11EdgeS000G025082F01LogK)) = q11EdgeS000G025082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F01LogY_exact : logCoordinate q11EdgeS000G025082F01LogDown = q11EdgeS000G025082F01LogY := by
  have hBridge1 : q11EdgeS000G025082F01LogDown = N3.frac (524134692581) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((524134692581 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-25621121307 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082F01LogDown - (1 : Rat)) = N3.frac (-25621121307) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((524134692581 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073890506469 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082F01LogDown + (1 : Rat)) = N3.frac (1073890506469) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25621121307 : Int) * 549755813888 * (1073890506469 : Int) = (-25621121307 : Int) * 549755813888 * (1073890506469 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082F01LogDown - (1 : Rat)) / (q11EdgeS000G025082F01LogDown + (1 : Rat))) = N3.frac (-25621121307) (1073890506469) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082F01LogDown = ((q11EdgeS000G025082F01LogDown - (1 : Rat)) / (q11EdgeS000G025082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082F01LogDown = N3.frac (-25621121307) (1073890506469) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt23 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25621121307 : Int) * 1073890506469 = (-25621121307 : Int) * 1073890506469 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082F01LogDown = q11EdgeS000G025082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082F01LogH0 : Rat := ((785494562602476845352394575663989850177362707123589318740356272697301926011176204794399089413314855953059300498158255233452 : Rat) / 785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385)
def q11EdgeS000G025082F01LogH1 : Rat := ((681222703308851921137627197061535228821979743817609857448580168389181860552433549649363147681074049 : Rat) / 2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355)
def q11EdgeS000G025082F01LogH2 : Rat := ((118148268796922304529916771571818628397825996508094729598875185760348290912 : Rat) / 590501150462471574810110294813447769369980630398931530631288002474175402185)
def q11EdgeS000G025082F01LogH3 : Rat := ((14636088151197777297539140114738742197889367411655 : Rat) / 102407257925841051326985905245223426713273935029117)
def q11EdgeS000G025082F01LogH4 : Rat := ((12691556995439950723821812 : Rat) / 114170841168540287753948139)
def q11EdgeS000G025082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F01LogP1 : Rat := ((656441857028009388249 : Rat) / 1153240819884245330847961)
def q11EdgeS000G025082F01LogP2 : Rat := ((430915911658381518671999602616083219286001 : Rat) / 1329964388647286380869946821366538009263297857521)
def q11EdgeS000G025082F01LogP3 : Rat := ((282871241271945604803838986456014006289488301524532406579602249 : Rat) / 1533769221980445648857429337177786413948001637399822157483864941491364681)
def q11EdgeS000G025082F01LogP4 : Rat := ((185688522920374065241682662034743528764010529095684189756737325429006794516234572001 : Rat) / 1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441)
def q11EdgeS000G025082F01LogP5 : Rat := ((121893718814638436453749412976455186239562970311414930217217957507017986469305350886000824117732353816249 : Rat) / 2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801)
def q11EdgeS000G025082F01LogP6 : Rat := ((80016139138731262504669403298115521772192935106794606648852050616643277246780528960887978581673786189767058717900955045858001 : Rat) / 2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761)
theorem q11EdgeS000G025082F01LogH6_exact : hsum (q11EdgeS000G025082F01LogY ^ 2) 6 0 = q11EdgeS000G025082F01LogH6 := by
  have hBridge1 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt2 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge6 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge8 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082F01LogH5_exact : hsum (q11EdgeS000G025082F01LogY ^ 2) 5 1 = q11EdgeS000G025082F01LogH5 := by
  have hBridge1 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt2 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge6 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge8 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656441857028009388249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1153240819884245330847961 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH6)) = q11EdgeS000G025082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 5 0 q11EdgeS000G025082F01LogH6 q11EdgeS000G025082F01LogH5 q11EdgeS000G025082F01LogH6_exact hBridge32
theorem q11EdgeS000G025082F01LogH4_exact : hsum (q11EdgeS000G025082F01LogY ^ 2) 4 2 = q11EdgeS000G025082F01LogH4 := by
  have hBridge1 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt2 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge6 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge8 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogH4 = N3.frac (12691556995439950723821812) (114170841168540287753948139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12685649018726698639327571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656441857028009388249 : Int) * (1 : Int) * (12685649018726698639327571 : Int) = (656441857028009388249 : Int) * 1153240819884245330847961 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH5) = N3.frac (656441857028009388249) (12685649018726698639327571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12685649018726698639327571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (114170841168540287753948139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12685649018726698639327571 + (656441857028009388249 : Int) * 9) * (114170841168540287753948139 : Int) = (12691556995439950723821812 : Int) * 9 * 12685649018726698639327571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH5)) = N3.frac (12691556995439950723821812) (114170841168540287753948139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (114170841168540287753948139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114170841168540287753948139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12691556995439950723821812 : Int) * 114170841168540287753948139 = (12691556995439950723821812 : Int) * 114170841168540287753948139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH5)) = q11EdgeS000G025082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 4 1 q11EdgeS000G025082F01LogH5 q11EdgeS000G025082F01LogH4 q11EdgeS000G025082F01LogH5_exact hBridge32
theorem q11EdgeS000G025082F01LogH3_exact : hsum (q11EdgeS000G025082F01LogY ^ 2) 3 3 = q11EdgeS000G025082F01LogH3 := by
  have hBridge1 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt2 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge6 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge8 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogH3 = N3.frac (14636088151197777297539140114738742197889367411655) (102407257925841051326985905245223426713273935029117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F01LogH4 = N3.frac (12691556995439950723821812) (114170841168540287753948139) := rfl
  have hInt19 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (114170841168540287753948139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14629608275120150189569415035031918101896276432731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656441857028009388249 : Int) * (12691556995439950723821812 : Int) * (14629608275120150189569415035031918101896276432731 : Int) = (925696582518158281389297100974870856155854132 : Int) * 1153240819884245330847961 * 114170841168540287753948139 := rfl
  have hBridge23 : ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH4) = N3.frac (925696582518158281389297100974870856155854132) (14629608275120150189569415035031918101896276432731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14629608275120150189569415035031918101896276432731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102407257925841051326985905245223426713273935029117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14629608275120150189569415035031918101896276432731 + (925696582518158281389297100974870856155854132 : Int) * 7) * (102407257925841051326985905245223426713273935029117 : Int) = (14636088151197777297539140114738742197889367411655 : Int) * 7 * 14629608275120150189569415035031918101896276432731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH4)) = N3.frac (14636088151197777297539140114738742197889367411655) (102407257925841051326985905245223426713273935029117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102407257925841051326985905245223426713273935029117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102407257925841051326985905245223426713273935029117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14636088151197777297539140114738742197889367411655 : Int) * 102407257925841051326985905245223426713273935029117 = (14636088151197777297539140114738742197889367411655 : Int) * 102407257925841051326985905245223426713273935029117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH4)) = q11EdgeS000G025082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 3 2 q11EdgeS000G025082F01LogH4 q11EdgeS000G025082F01LogH3 q11EdgeS000G025082F01LogH4_exact hBridge32
theorem q11EdgeS000G025082F01LogH2_exact : hsum (q11EdgeS000G025082F01LogY ^ 2) 2 4 = q11EdgeS000G025082F01LogH2 := by
  have hBridge1 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt2 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge6 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge8 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogH2 = N3.frac (118148268796922304529916771571818628397825996508094729598875185760348290912) (590501150462471574810110294813447769369980630398931530631288002474175402185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F01LogH3 = N3.frac (14636088151197777297539140114738742197889367411655) (102407257925841051326985905245223426713273935029117) := rfl
  have hInt19 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102407257925841051326985905245223426713273935029117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118100230092494314962022058962689553873996126079786306126257600494835080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656441857028009388249 : Int) * (14636088151197777297539140114738742197889367411655 : Int) * (118100230092494314962022058962689553873996126079786306126257600494835080437 : Int) = (9607740885597913578942521825814904765974085661684694523517053102642095 : Int) * 1153240819884245330847961 * 102407257925841051326985905245223426713273935029117 := rfl
  have hBridge23 : ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH3) = N3.frac (9607740885597913578942521825814904765974085661684694523517053102642095) (118100230092494314962022058962689553873996126079786306126257600494835080437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (118100230092494314962022058962689553873996126079786306126257600494835080437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (590501150462471574810110294813447769369980630398931530631288002474175402185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 118100230092494314962022058962689553873996126079786306126257600494835080437 + (9607740885597913578942521825814904765974085661684694523517053102642095 : Int) * 5) * (590501150462471574810110294813447769369980630398931530631288002474175402185 : Int) = (118148268796922304529916771571818628397825996508094729598875185760348290912 : Int) * 5 * 118100230092494314962022058962689553873996126079786306126257600494835080437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH3)) = N3.frac (118148268796922304529916771571818628397825996508094729598875185760348290912) (590501150462471574810110294813447769369980630398931530631288002474175402185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (590501150462471574810110294813447769369980630398931530631288002474175402185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (590501150462471574810110294813447769369980630398931530631288002474175402185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118148268796922304529916771571818628397825996508094729598875185760348290912 : Int) * 590501150462471574810110294813447769369980630398931530631288002474175402185 = (118148268796922304529916771571818628397825996508094729598875185760348290912 : Int) * 590501150462471574810110294813447769369980630398931530631288002474175402185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH3)) = q11EdgeS000G025082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 2 3 q11EdgeS000G025082F01LogH3 q11EdgeS000G025082F01LogH2 q11EdgeS000G025082F01LogH3_exact hBridge32
theorem q11EdgeS000G025082F01LogH1_exact : hsum (q11EdgeS000G025082F01LogY ^ 2) 1 5 = q11EdgeS000G025082F01LogH1 := by
  have hBridge1 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt2 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge6 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge8 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogH1 = N3.frac (681222703308851921137627197061535228821979743817609857448580168389181860552433549649363147681074049) (2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F01LogH2 = N3.frac (118148268796922304529916771571818628397825996508094729598875185760348290912) (590501150462471574810110294813447769369980630398931530631288002474175402185) := rfl
  have hInt19 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (590501150462471574810110294813447769369980630398931530631288002474175402185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (680990030901930832855021142201885481783229923180028493693599551282368814883939440363962294262194785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656441857028009388249 : Int) * (118148268796922304529916771571818628397825996508094729598875185760348290912 : Int) * (680990030901930832855021142201885481783229923180028493693599551282368814883939440363962294262194785 : Int) = (77557468973696094202018286549915679583273545860454584993539035604348556164703095133617806293088 : Int) * 1153240819884245330847961 * 590501150462471574810110294813447769369980630398931530631288002474175402185 := rfl
  have hBridge23 : ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH2) = N3.frac (77557468973696094202018286549915679583273545860454584993539035604348556164703095133617806293088) (680990030901930832855021142201885481783229923180028493693599551282368814883939440363962294262194785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (680990030901930832855021142201885481783229923180028493693599551282368814883939440363962294262194785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 680990030901930832855021142201885481783229923180028493693599551282368814883939440363962294262194785 + (77557468973696094202018286549915679583273545860454584993539035604348556164703095133617806293088 : Int) * 3) * (2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355 : Int) = (681222703308851921137627197061535228821979743817609857448580168389181860552433549649363147681074049 : Int) * 3 * 680990030901930832855021142201885481783229923180028493693599551282368814883939440363962294262194785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH2)) = N3.frac (681222703308851921137627197061535228821979743817609857448580168389181860552433549649363147681074049) (2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (681222703308851921137627197061535228821979743817609857448580168389181860552433549649363147681074049 : Int) * 2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355 = (681222703308851921137627197061535228821979743817609857448580168389181860552433549649363147681074049 : Int) * 2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH2)) = q11EdgeS000G025082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 1 4 q11EdgeS000G025082F01LogH2 q11EdgeS000G025082F01LogH1 q11EdgeS000G025082F01LogH2_exact hBridge32
theorem q11EdgeS000G025082F01LogH0_exact : hsum (q11EdgeS000G025082F01LogY ^ 2) 0 6 = q11EdgeS000G025082F01LogH0 := by
  have hBridge1 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt2 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge6 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge8 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F01LogH0 = N3.frac (785494562602476845352394575663989850177362707123589318740356272697301926011176204794399089413314855953059300498158255233452) (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F01LogH1 = N3.frac (681222703308851921137627197061535228821979743817609857448580168389181860552433549649363147681074049) (2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355) := rfl
  have hInt19 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (656441857028009388249 : Int) * (681222703308851921137627197061535228821979743817609857448580168389181860552433549649363147681074049 : Int) * (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 : Int) = (149061032136567810276870840076790819601312825872027323224817413230418021913989638954870310815010574233020306689253150067 : Int) * 1153240819884245330847961 * 2042970092705792498565063426605656445349689769540085481080798653847106444651818321091886882786584355 := rfl
  have hBridge23 : ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH1) = N3.frac (149061032136567810276870840076790819601312825872027323224817413230418021913989638954870310815010574233020306689253150067) (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 + (149061032136567810276870840076790819601312825872027323224817413230418021913989638954870310815010574233020306689253150067 : Int) * 1) * (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 : Int) = (785494562602476845352394575663989850177362707123589318740356272697301926011176204794399089413314855953059300498158255233452 : Int) * 1 * 785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH1)) = N3.frac (785494562602476845352394575663989850177362707123589318740356272697301926011176204794399089413314855953059300498158255233452) (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (785494562602476845352394575663989850177362707123589318740356272697301926011176204794399089413314855953059300498158255233452 : Int) * 785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 = (785494562602476845352394575663989850177362707123589318740356272697301926011176204794399089413314855953059300498158255233452 : Int) * 785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F01LogY ^ 2) * q11EdgeS000G025082F01LogH1)) = q11EdgeS000G025082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 0 5 q11EdgeS000G025082F01LogH1 q11EdgeS000G025082F01LogH0 q11EdgeS000G025082F01LogH1_exact hBridge32
theorem q11EdgeS000G025082F01LogP0_exact : (q11EdgeS000G025082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F01LogP0 := by
  have hBridge1 : q11EdgeS000G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082F01LogP1_exact : (q11EdgeS000G025082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F01LogP1 := by
  have hBridge1 : q11EdgeS000G025082F01LogP1 = N3.frac (656441857028009388249) (1153240819884245330847961) := rfl
  have hBridge2 : q11EdgeS000G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt4 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge8 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge10 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (656441857028009388249 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1 * 1153240819884245330847961 := rfl
  have hBridge15 : (q11EdgeS000G025082F01LogP0 * (q11EdgeS000G025082F01LogY ^ 2)) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (656441857028009388249 : Int) * 1153240819884245330847961 = (656441857028009388249 : Int) * 1153240819884245330847961 := rfl
  have hBridge19 : (q11EdgeS000G025082F01LogP0 * (q11EdgeS000G025082F01LogY ^ 2)) = q11EdgeS000G025082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 0 q11EdgeS000G025082F01LogP0 q11EdgeS000G025082F01LogP1 q11EdgeS000G025082F01LogP0_exact hBridge19
theorem q11EdgeS000G025082F01LogP2_exact : (q11EdgeS000G025082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F01LogP2 := by
  have hBridge1 : q11EdgeS000G025082F01LogP2 = N3.frac (430915911658381518671999602616083219286001) (1329964388647286380869946821366538009263297857521) := rfl
  have hBridge2 : q11EdgeS000G025082F01LogP1 = N3.frac (656441857028009388249) (1153240819884245330847961) := rfl
  have hBridge3 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt4 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge8 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge10 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge9.trans hBridge8
  have hInt11 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1329964388647286380869946821366538009263297857521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (656441857028009388249 : Int) * (656441857028009388249 : Int) * (1329964388647286380869946821366538009263297857521 : Int) = (430915911658381518671999602616083219286001 : Int) * 1153240819884245330847961 * 1153240819884245330847961 := rfl
  have hBridge15 : (q11EdgeS000G025082F01LogP1 * (q11EdgeS000G025082F01LogY ^ 2)) = N3.frac (430915911658381518671999602616083219286001) (1329964388647286380869946821366538009263297857521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1329964388647286380869946821366538009263297857521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1329964388647286380869946821366538009263297857521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (430915911658381518671999602616083219286001 : Int) * 1329964388647286380869946821366538009263297857521 = (430915911658381518671999602616083219286001 : Int) * 1329964388647286380869946821366538009263297857521 := rfl
  have hBridge19 : (q11EdgeS000G025082F01LogP1 * (q11EdgeS000G025082F01LogY ^ 2)) = q11EdgeS000G025082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 1 q11EdgeS000G025082F01LogP1 q11EdgeS000G025082F01LogP2 q11EdgeS000G025082F01LogP1_exact hBridge19
theorem q11EdgeS000G025082F01LogP3_exact : (q11EdgeS000G025082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F01LogP3 := by
  have hBridge1 : q11EdgeS000G025082F01LogP3 = N3.frac (282871241271945604803838986456014006289488301524532406579602249) (1533769221980445648857429337177786413948001637399822157483864941491364681) := rfl
  have hBridge2 : q11EdgeS000G025082F01LogP2 = N3.frac (430915911658381518671999602616083219286001) (1329964388647286380869946821366538009263297857521) := rfl
  have hBridge3 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt4 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge8 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge10 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge9.trans hBridge8
  have hInt11 : (1329964388647286380869946821366538009263297857521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1533769221980445648857429337177786413948001637399822157483864941491364681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (430915911658381518671999602616083219286001 : Int) * (656441857028009388249 : Int) * (1533769221980445648857429337177786413948001637399822157483864941491364681 : Int) = (282871241271945604803838986456014006289488301524532406579602249 : Int) * 1329964388647286380869946821366538009263297857521 * 1153240819884245330847961 := rfl
  have hBridge15 : (q11EdgeS000G025082F01LogP2 * (q11EdgeS000G025082F01LogY ^ 2)) = N3.frac (282871241271945604803838986456014006289488301524532406579602249) (1533769221980445648857429337177786413948001637399822157483864941491364681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1533769221980445648857429337177786413948001637399822157483864941491364681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1533769221980445648857429337177786413948001637399822157483864941491364681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282871241271945604803838986456014006289488301524532406579602249 : Int) * 1533769221980445648857429337177786413948001637399822157483864941491364681 = (282871241271945604803838986456014006289488301524532406579602249 : Int) * 1533769221980445648857429337177786413948001637399822157483864941491364681 := rfl
  have hBridge19 : (q11EdgeS000G025082F01LogP2 * (q11EdgeS000G025082F01LogY ^ 2)) = q11EdgeS000G025082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 2 q11EdgeS000G025082F01LogP2 q11EdgeS000G025082F01LogP3 q11EdgeS000G025082F01LogP2_exact hBridge19
theorem q11EdgeS000G025082F01LogP4_exact : (q11EdgeS000G025082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F01LogP4 := by
  have hBridge1 : q11EdgeS000G025082F01LogP4 = N3.frac (185688522920374065241682662034743528764010529095684189756737325429006794516234572001) (1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441) := rfl
  have hBridge2 : q11EdgeS000G025082F01LogP3 = N3.frac (282871241271945604803838986456014006289488301524532406579602249) (1533769221980445648857429337177786413948001637399822157483864941491364681) := rfl
  have hBridge3 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt4 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge8 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge10 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge9.trans hBridge8
  have hInt11 : (1533769221980445648857429337177786413948001637399822157483864941491364681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282871241271945604803838986456014006289488301524532406579602249 : Int) * (656441857028009388249 : Int) * (1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441 : Int) = (185688522920374065241682662034743528764010529095684189756737325429006794516234572001 : Int) * 1533769221980445648857429337177786413948001637399822157483864941491364681 * 1153240819884245330847961 := rfl
  have hBridge15 : (q11EdgeS000G025082F01LogP3 * (q11EdgeS000G025082F01LogY ^ 2)) = N3.frac (185688522920374065241682662034743528764010529095684189756737325429006794516234572001) (1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185688522920374065241682662034743528764010529095684189756737325429006794516234572001 : Int) * 1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441 = (185688522920374065241682662034743528764010529095684189756737325429006794516234572001 : Int) * 1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441 := rfl
  have hBridge19 : (q11EdgeS000G025082F01LogP3 * (q11EdgeS000G025082F01LogY ^ 2)) = q11EdgeS000G025082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 3 q11EdgeS000G025082F01LogP3 q11EdgeS000G025082F01LogP4 q11EdgeS000G025082F01LogP3_exact hBridge19
theorem q11EdgeS000G025082F01LogP5_exact : (q11EdgeS000G025082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F01LogP5 := by
  have hBridge1 : q11EdgeS000G025082F01LogP5 = N3.frac (121893718814638436453749412976455186239562970311414930217217957507017986469305350886000824117732353816249) (2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801) := rfl
  have hBridge2 : q11EdgeS000G025082F01LogP4 = N3.frac (185688522920374065241682662034743528764010529095684189756737325429006794516234572001) (1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441) := rfl
  have hBridge3 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt4 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge8 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge10 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge9.trans hBridge8
  have hInt11 : (1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (185688522920374065241682662034743528764010529095684189756737325429006794516234572001 : Int) * (656441857028009388249 : Int) * (2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801 : Int) = (121893718814638436453749412976455186239562970311414930217217957507017986469305350886000824117732353816249 : Int) * 1768805275069950215207847122602299952683714086181892191411946886447711207490751793153148816265441 * 1153240819884245330847961 := rfl
  have hBridge15 : (q11EdgeS000G025082F01LogP4 * (q11EdgeS000G025082F01LogY ^ 2)) = N3.frac (121893718814638436453749412976455186239562970311414930217217957507017986469305350886000824117732353816249) (2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121893718814638436453749412976455186239562970311414930217217957507017986469305350886000824117732353816249 : Int) * 2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801 = (121893718814638436453749412976455186239562970311414930217217957507017986469305350886000824117732353816249 : Int) * 2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801 := rfl
  have hBridge19 : (q11EdgeS000G025082F01LogP4 * (q11EdgeS000G025082F01LogY ^ 2)) = q11EdgeS000G025082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 4 q11EdgeS000G025082F01LogP4 q11EdgeS000G025082F01LogP5 q11EdgeS000G025082F01LogP4_exact hBridge19
theorem q11EdgeS000G025082F01LogP6_exact : (q11EdgeS000G025082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F01LogP6 := by
  have hBridge1 : q11EdgeS000G025082F01LogP6 = N3.frac (80016139138731262504669403298115521772192935106794606648852050616643277246780528960887978581673786189767058717900955045858001) (2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761) := rfl
  have hBridge2 : q11EdgeS000G025082F01LogP5 = N3.frac (121893718814638436453749412976455186239562970311414930217217957507017986469305350886000824117732353816249) (2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801) := rfl
  have hBridge3 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hInt4 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge8 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge10 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge9.trans hBridge8
  have hInt11 : (2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121893718814638436453749412976455186239562970311414930217217957507017986469305350886000824117732353816249 : Int) * (656441857028009388249 : Int) * (2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761 : Int) = (80016139138731262504669403298115521772192935106794606648852050616643277246780528960887978581673786189767058717900955045858001 : Int) * 2039858445637247474135370661880293660669510115059005951732808974763822098673408351053101867798700897087860468029789615801 * 1153240819884245330847961 := rfl
  have hBridge15 : (q11EdgeS000G025082F01LogP5 * (q11EdgeS000G025082F01LogY ^ 2)) = N3.frac (80016139138731262504669403298115521772192935106794606648852050616643277246780528960887978581673786189767058717900955045858001) (2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80016139138731262504669403298115521772192935106794606648852050616643277246780528960887978581673786189767058717900955045858001 : Int) * 2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761 = (80016139138731262504669403298115521772192935106794606648852050616643277246780528960887978581673786189767058717900955045858001 : Int) * 2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761 := rfl
  have hBridge19 : (q11EdgeS000G025082F01LogP5 * (q11EdgeS000G025082F01LogY ^ 2)) = q11EdgeS000G025082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01LogY ^ 2) 5 q11EdgeS000G025082F01LogP5 q11EdgeS000G025082F01LogP6 q11EdgeS000G025082F01LogP5_exact hBridge19
def q11EdgeS000G025082F01LogPositive : QI := ⟨((1498009394797 : Rat) / 549755813888), ((2996018789597 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082F01LogPositive_exact : logPos q11EdgeS000G025082F01LogArgument q11EdgeS000G025082F01LogK = q11EdgeS000G025082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082F01LogArgument q11EdgeS000G025082F01LogK q11EdgeS000G025082F01LogDown q11EdgeS000G025082F01LogUp q11EdgeS000G025082F01LogY q11EdgeS000G025082F01LogH0 q11EdgeS000G025082F01LogP6 q11EdgeS000G025082F01LogPositive
    q11EdgeS000G025082F01LogDown_exact q11EdgeS000G025082F01LogUp_exact q11EdgeS000G025082F01LogY_exact q11EdgeS000G025082F01LogH0_exact q11EdgeS000G025082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F01LogDown = N3.frac (524134692581) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G025082F01LogUp = N3.frac (1048269385163) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082F01LogY = N3.frac (-25621121307) (1073890506469) := rfl
  have hBridge7 : q11EdgeS000G025082F01LogH0 = N3.frac (785494562602476845352394575663989850177362707123589318740356272697301926011176204794399089413314855953059300498158255233452) (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385) := rfl
  have hBridge8 : q11EdgeS000G025082F01LogP6 = N3.frac (80016139138731262504669403298115521772192935106794606648852050616643277246780528960887978581673786189767058717900955045858001) (2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (524134692581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524134692580 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073890506469 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073890506468 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25621121307 : Int) * 1 < (0 : Int) * 1073890506469 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25621121306 rfl
  have hBridge16 : q11EdgeS000G025082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082F01LogY) = N3.frac (25621121307) (1073890506469) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25621121307) (1073890506469))
  have hInt18 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25621121307 : Int) * (785494562602476845352394575663989850177362707123589318740356272697301926011176204794399089413314855953059300498158255233452 : Int) * (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 : Int) = (-20125251474426964873432380586015874023010965384551394976696156499175944737937084180789174064028879385358563435827878187419741296361764 : Int) * 1073890506469 * 785345501570340277542117704823913059357761394297717291417131455284071507989262215155444219102499845378826280191469002083385 := rfl
  have hBridge22 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0) = N3.frac (-20125251474426964873432380586015874023010965384551394976696156499175944737937084180789174064028879385358563435827878187419741296361764) (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20125251474426964873432380586015874023010965384551394976696156499175944737937084180789174064028879385358563435827878187419741296361764 : Int) * (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 : Int) = (-40250502948853929746864761172031748046021930769102789953392312998351889475874168361578348128057758770717126871655756374839482592723528 : Int) * 1 * 843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) = N3.frac (-40250502948853929746864761172031748046021930769102789953392312998351889475874168361578348128057758770717126871655756374839482592723528) (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2526271602399401709750475949477147706725017743739725651736694833962970335929698206078318047815700800276493786716866897088491766570161541362269165564915761909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25621121307 : Int) * (80016139138731262504669403298115521772192935106794606648852050616643277246780528960887978581673786189767058717900955045858001 : Int) * (2526271602399401709750475949477147706725017743739725651736694833962970335929698206078318047815700800276493786716866897088491766570161541362269165564915761909 : Int) = (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307 : Int) * 1073890506469 * 2352448026294501560123071539454905242192975663713726942525886245164672018198722235042384590725511477076256882345603322866515600004536891734231761 := rfl
  have hBridge32 : ((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) = N3.frac (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307) (2526271602399401709750475949477147706725017743739725651736694833962970335929698206078318047815700800276493786716866897088491766570161541362269165564915761909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073890506469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25621121307 : Int) * (-25621121307 : Int) * (1153240819884245330847961 : Int) = (656441857028009388249 : Int) * 1073890506469 * 1073890506469 := rfl
  have hBridge37 : (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) = N3.frac (656441857028009388249) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082F01LogY ^ 2) = (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogY) := pow_two q11EdgeS000G025082F01LogY
  have hBridge39 : (q11EdgeS000G025082F01LogY ^ 2) = N3.frac (656441857028009388249) (1153240819884245330847961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1153240819884245330847961 - (656441857028009388249 : Int) * 1) * (1153240819884245330847961 : Int) = (1152584378027217321459712 : Int) * 1 * 1153240819884245330847961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2)) = N3.frac (1152584378027217321459712) (1153240819884245330847961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2526271602399401709750475949477147706725017743739725651736694833962970335929698206078318047815700800276493786716866897088491766570161541362269165564915761909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1153240819884245330847961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2524833610963924562437021740957582839376950078195472856450474443178331747692658297622955308298571736393396541183685970961202502661578206361119816366663139328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1152584378027217321459712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307 : Int) * 1153240819884245330847961 * (2524833610963924562437021740957582839376950078195472856450474443178331747692658297622955308298571736393396541183685970961202502661578206361119816366663139328 : Int) = (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307 : Int) * 2526271602399401709750475949477147706725017743739725651736694833962970335929698206078318047815700800276493786716866897088491766570161541362269165564915761909 * (1152584378027217321459712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))) = N3.frac (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307) (2524833610963924562437021740957582839376950078195472856450474443178331747692658297622955308298571736393396541183685970961202502661578206361119816366663139328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2524833610963924562437021740957582839376950078195472856450474443178331747692658297622955308298571736393396541183685970961202502661578206361119816366663139328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307 : Int) * (1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664 : Int) = (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307 : Int) * 1 * 2524833610963924562437021740957582839376950078195472856450474443178331747692658297622955308298571736393396541183685970961202502661578206361119816366663139328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2)))) = N3.frac (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307) (1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS000G025082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS000G025082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G025082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1048269385163 : Int) * 549755813888 - (524134692581 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G025082F01LogUp - q11EdgeS000G025082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1048269385162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (524134692581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1048269385162 : Int) = (1 : Int) * 1099511627776 * (524134692581 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082F01LogUp - q11EdgeS000G025082F01LogDown) / q11EdgeS000G025082F01LogDown) = N3.frac (1) (1048269385162) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40250502948853929746864761172031748046021930769102789953392312998351889475874168361578348128057758770717126871655756374839482592723528 : Int) * 1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664 - (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307 : Int) * 843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565) * (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) = (-23196050453293741654699220437465705317839137166066525310617912312299913469269019642949113943443583756624350455188095341822647328966558141549746786481551265163 : Int) * 843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 * 1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) = N3.frac (-23196050453293741654699220437465705317839137166066525310617912312299913469269019642949113943443583756624350455188095341822647328966558141549746786481551265163) (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-23196050453293741654699220437465705317839137166066525310617912312299913469269019642949113943443583756624350455188095341822647328966558141549746786481551265163 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640) * (46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 : Int) = (126301436389935632535654676525648556170304499839048389036219845927494610533638676489157371922268650914353363247456906531428746668900912563634261114400760145827733481637541477 : Int) * 486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) + ((q11EdgeS000G025082F01LogK : Rat) * L2.lo)) = N3.frac (126301436389935632535654676525648556170304499839048389036219845927494610533638676489157371922268650914353363247456906531428746668900912563634261114400760145827733481637541477) (46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40250502948853929746864761172031748046021930769102789953392312998351889475874168361578348128057758770717126871655756374839482592723528 : Int) * 1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664 + (2050103207391224178705395435832323667824954809779563616883587141144721559485796907712537557679081883070003133483932261641081591517527307 : Int) * 843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565) * (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) = (-23196050453293741653120640967774462700235982680475636086392697108769649484268657544267678342639520137685696535775202291858744916183930300086113961013055238773 : Int) * 843375078434523555478374808512163839776129643588431230650522165258162577983001380046924840014661763577861943203583948940440333819917565 * 1262416805481962281218510870478791419688475039097736428225237221589165873846329148811477654149285868196698270591842985480601251330789103180559908183331569664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) = N3.frac (-23196050453293741653120640967774462700235982680475636086392697108769649484268657544267678342639520137685696535775202291858744916183930300086113961013055238773) (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1048269385162 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-23196050453293741653120640967774462700235982680475636086392697108769649484268657544267678342639520137685696535775202291858744916183930300086113961013055238773 : Int) * 1048269385162 + (1 : Int) * 486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640) * (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) = (-23196050452830091300463013633614941236198861898391506706467135736662254219614972338573209149522795768631871968086421364413957392255645489129842768041413096053 : Int) * 486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 * 1048269385162 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) + ((q11EdgeS000G025082F01LogUp - q11EdgeS000G025082F01LogDown) / q11EdgeS000G025082F01LogDown)) = N3.frac (-23196050452830091300463013633614941236198861898391506706467135736662254219614972338573209149522795768631871968086421364413957392255645489129842768041413096053) (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-23196050452830091300463013633614941236198861898391506706467135736662254219614972338573209149522795768631871968086421364413957392255645489129842768041413096053 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640) * (46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 : Int) = (126301436389979849679302855454433211359314813064624060937013973214009672231514740086419107861260591877827842357649355549376096720153501870471345879404875573608653725721168283 : Int) * 486030470110555478269126685134334696580062890052628524866716330311828861430836722292418896847475059255728834177859549410031481762353804724515564650582654320640 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) + ((q11EdgeS000G025082F01LogUp - q11EdgeS000G025082F01LogDown) / q11EdgeS000G025082F01LogDown)) + ((q11EdgeS000G025082F01LogK : Rat) * L2.hi)) = N3.frac (126301436389979849679302855454433211359314813064624060937013973214009672231514740086419107861260591877827842357649355549376096720153501870471345879404875573608653725721168283) (46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2996018789594 : Int) * 46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 ≤ (126301436389935632535654676525648556170304499839048389036219845927494610533638676489157371922268650914353363247456906531428746668900912563634261114400760145827733481637541477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45435645295761667186719409290532804805270900731065591675786495374590284507003791673941704481200963313831140359250658176670853250431061344422930604843559279989035406985265152 rfl
  have hInt115 : (126301436389935632535654676525648556170304499839048389036219845927494610533638676489157371922268650914353363247456906531428746668900912563634261114400760145827733481637541477 : Int) * 1099511627776 < ((2996018789594 : Int)+1) * 46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 915832337767564673358132550433867765917347908291834478037007195736412025325455065676491705577587716874200424618088524572688635169391529237687667039704720010964593014734847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) + ((q11EdgeS000G025082F01LogK : Rat) * L2.lo))) = N3.frac (2996018789594) 1099511627776 := root129_rdn_cert (2996018789594 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2996018789597 : Int)-1) * 46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 < (126301436389979849679302855454433211359314813064624060937013973214009672231514740086419107861260591877827842357649355549376096720153501870471345879404875573608653725721168283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1349953616917636512684533848213900767222489759405619225652912006717899174894676795214149403162148333828151138696657892595265974484751609267087399471220367608778341753028607 rfl
  have hInt119 : (126301436389979849679302855454433211359314813064624060937013973214009672231514740086419107861260591877827842357649355549376096720153501870471345879404875573608653725721168283 : Int) * 1099511627776 ≤ (2996018789597 : Int) * 46351477633529231860077541840966672571188248639357426153823502570326696532329246739618196186778551030705340783868746701243541885600452873660618271883264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45001524016611595347393007992752771803965758879951806928170590563608797357434569944404046783616402696877189645172088808648275911115701264393530872412043632391221658246971392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) + ((q11EdgeS000G025082F01LogUp - q11EdgeS000G025082F01LogDown) / q11EdgeS000G025082F01LogDown)) + ((q11EdgeS000G025082F01LogK : Rat) * L2.hi))) = N3.frac (2996018789597) 1099511627776 := root129_rup_cert (2996018789597 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082F01LogPositive.lo = N3.frac (1498009394797) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G025082F01LogPositive.hi = N3.frac (2996018789597) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2996018789594 : Int) * 549755813888 = (1498009394797 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) + ((q11EdgeS000G025082F01LogK : Rat) * L2.lo))) = q11EdgeS000G025082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2996018789597 : Int) * 1099511627776 = (2996018789597 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082F01LogY * q11EdgeS000G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082F01LogY) * q11EdgeS000G025082F01LogP6) / ((1 : Rat) - (q11EdgeS000G025082F01LogY ^ 2))))) + ((q11EdgeS000G025082F01LogUp - q11EdgeS000G025082F01LogDown) / q11EdgeS000G025082F01LogDown)) + ((q11EdgeS000G025082F01LogK : Rat) * L2.hi))) = q11EdgeS000G025082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082F01LogValue : QI := ⟨((1498009394797 : Rat) / 549755813888), ((2996018789597 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082F01LogValue_exact : logI q11EdgeS000G025082F01LogArgument = q11EdgeS000G025082F01LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082F01LogArgument q11EdgeS000G025082F01LogK q11EdgeS000G025082F01LogPositive q11EdgeS000G025082F01LogValue q11EdgeS000G025082F01LogK_exact q11EdgeS000G025082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F01LogArgument = N3.frac (381650069312439627493368924484873663547431001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (381650069312439627493368924484873663547431001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 381650069312439627493368924484873663547431000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F01LogPositive.lo = N3.frac (1498009394797) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G025082F01LogPositive.hi = N3.frac (2996018789597) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082F01LogValue.lo = N3.frac (1498009394797) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G025082F01LogValue.hi = N3.frac (2996018789597) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1498009394797 : Int) * 549755813888 = (1498009394797 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G025082F01LogPositive.lo = q11EdgeS000G025082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2996018789597 : Int) * 1099511627776 = (2996018789597 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082F01LogPositive.hi = q11EdgeS000G025082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082F01AtanMagnitude : Rat := ((19534582321961825315749 : Rat) / 223970576050000000000)
def q11EdgeS000G025082F01AtanReduced : Rat := ((223970576050000000000 : Rat) / 19534582321961825315749)
def q11EdgeS000G025082F01AtanRatio : Rat := ((223970576050000000000 : Rat) / 19534582321961825315749)
def q11EdgeS000G025082F01AtanDown : Rat := ((12606271717 : Rat) / 1099511627776)
def q11EdgeS000G025082F01AtanUp : Rat := ((6303135859 : Rat) / 549755813888)
def q11EdgeS000G025082F01AtanIndex : Nat := 0
theorem q11EdgeS000G025082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082F01AtanArgument = q11EdgeS000G025082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082F01AtanArgument = N3.frac (19534582321961825315749) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (19534582321961825315749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534582321961825315749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082F01AtanMagnitude = N3.frac (19534582321961825315749) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19534582321961825315749 : Int) * 223970576050000000000 = (19534582321961825315749 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082F01AtanArgument = q11EdgeS000G025082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082F01AtanMagnitude = q11EdgeS000G025082F01AtanReduced := by
  have hBridge1 : q11EdgeS000G025082F01AtanMagnitude = N3.frac (19534582321961825315749) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (19534582321961825315749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19310611745911825315748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (19534582321961825315749 : Int) = (223970576050000000000 : Int) * 1 * (19534582321961825315749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082F01AtanMagnitude) = N3.frac (223970576050000000000) (19534582321961825315749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082F01AtanReduced = N3.frac (223970576050000000000) (19534582321961825315749) := rfl
  have hInt14 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 19534582321961825315749 = (223970576050000000000 : Int) * 19534582321961825315749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082F01AtanMagnitude) = q11EdgeS000G025082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082F01AtanIndex_exact : atIdx q11EdgeS000G025082F01AtanReduced = q11EdgeS000G025082F01AtanIndex := by
  have hBridge1 : q11EdgeS000G025082F01AtanReduced = N3.frac (223970576050000000000) (19534582321961825315749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19534582321961825315749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19534582321961825315748 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 19534582321961825315749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17742817713561825315748 rfl
  have hBridge13 : q11EdgeS000G025082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082F01AtanIndex]
theorem q11EdgeS000G025082F01AtanRatio_exact : (q11EdgeS000G025082F01AtanReduced - (q11EdgeS000G025082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082F01AtanReduced * ((q11EdgeS000G025082F01AtanIndex : Rat) / 4)) = q11EdgeS000G025082F01AtanRatio := by
  have hBridge1 : q11EdgeS000G025082F01AtanReduced = N3.frac (223970576050000000000) (19534582321961825315749) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 19534582321961825315749) * (19534582321961825315749 : Int) = (223970576050000000000 : Int) * 19534582321961825315749 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082F01AtanReduced - ((q11EdgeS000G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (19534582321961825315749) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19534582321961825315749 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082F01AtanReduced * ((q11EdgeS000G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082F01AtanReduced * ((q11EdgeS000G025082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (19534582321961825315749 : Int) = (223970576050000000000 : Int) * 19534582321961825315749 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F01AtanReduced - ((q11EdgeS000G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F01AtanReduced * ((q11EdgeS000G025082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (19534582321961825315749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082F01AtanRatio = N3.frac (223970576050000000000) (19534582321961825315749) := rfl
  have hInt35 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19534582321961825315749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 19534582321961825315749 = (223970576050000000000 : Int) * 19534582321961825315749 := rfl
  have hBridge38 : ((q11EdgeS000G025082F01AtanReduced - ((q11EdgeS000G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F01AtanReduced * ((q11EdgeS000G025082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082F01AtanDown_exact : rdn q11EdgeS000G025082F01AtanRatio = q11EdgeS000G025082F01AtanDown := by
  have hBridge1 : q11EdgeS000G025082F01AtanRatio = N3.frac (223970576050000000000) (19534582321961825315749) := rfl
  have hInt2 : 0 < (19534582321961825315749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12606271717 : Int) * 19534582321961825315749 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17908353933178786628967 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((12606271717 : Int)+1) * 19534582321961825315749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1626228388783038686781 rfl
  have hBridge5 : (rdn q11EdgeS000G025082F01AtanRatio) = N3.frac (12606271717) 1099511627776 := root129_rdn_cert (12606271717 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12606271717 : Int) * 1099511627776 = (12606271717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082F01AtanRatio) = q11EdgeS000G025082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082F01AtanUp_exact : rup q11EdgeS000G025082F01AtanRatio = q11EdgeS000G025082F01AtanUp := by
  have hBridge1 : q11EdgeS000G025082F01AtanRatio = N3.frac (223970576050000000000) (19534582321961825315749) := rfl
  have hInt2 : 0 < (19534582321961825315749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12606271718 : Int)-1) * 19534582321961825315749 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17908353933178786628966 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (12606271718 : Int) * 19534582321961825315749 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1626228388783038686782 rfl
  have hBridge5 : (rup q11EdgeS000G025082F01AtanRatio) = N3.frac (12606271718) 1099511627776 := root129_rup_cert (12606271718 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F01AtanUp = N3.frac (6303135859) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12606271718 : Int) * 549755813888 = (6303135859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082F01AtanRatio) = q11EdgeS000G025082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082F01AtanH0 : Rat := ((8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G025082F01AtanH1 : Rat := ((2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G025082F01AtanH2 : Rat := ((1224310059418067060922720342442065045670404310233256341230564858656746688813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G025082F01AtanH3 : Rat := ((144673870433108218791166190375239251610750725565519 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G025082F01AtanH4 : Rat := ((13296753752981495414615135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G025082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F01AtanP1 : Rat := ((158918086602834128089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G025082F01AtanP2 : Rat := ((25254958249505887986174421296824858791921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G025082F01AtanP3 : Rat := ((4013469642245936900758213193866201785577923997174241912368969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G025082F01AtanP4 : Rat := ((637812916184285505940267320820652101583733761819402681017900102325841371574870241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G025082F01AtanP5 : Rat := ((101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G025082F01AtanP6 : Rat := ((16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G025082F01AtanH6_exact : hsum (-q11EdgeS000G025082F01AtanDown ^ 2) 6 0 = q11EdgeS000G025082F01AtanH6 := by
  have hBridge1 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge8 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (-158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082F01AtanH5_exact : hsum (-q11EdgeS000G025082F01AtanDown ^ 2) 5 1 = q11EdgeS000G025082F01AtanH5 := by
  have hBridge1 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge8 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (-158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-158918086602834128089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH6)) = q11EdgeS000G025082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F01AtanDown ^ 2) 5 0 q11EdgeS000G025082F01AtanH6 q11EdgeS000G025082F01AtanH5 q11EdgeS000G025082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_19ccfada98bdede0 : q11EdgeS000G025082F01AtanH4 = N3.frac (13296753752981495414615135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanH4_exact : hsum (-q11EdgeS000G025082F01AtanDown ^ 2) 4 2 = q11EdgeS000G025082F01AtanH4 := by
  have hBridge1 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge8 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (-158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F01AtanH4 = N3.frac (13296753752981495414615135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19ccfada98bdede0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-158918086602834128089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-158918086602834128089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH5) = N3.frac (-158918086602834128089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-158918086602834128089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296753752981495414615135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH5)) = N3.frac (13296753752981495414615135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296753752981495414615135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296753752981495414615135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH5)) = q11EdgeS000G025082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F01AtanDown ^ 2) 4 1 q11EdgeS000G025082F01AtanH5 q11EdgeS000G025082F01AtanH4 q11EdgeS000G025082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_98c3bf90b3362649 : q11EdgeS000G025082F01AtanH3 = N3.frac (144673870433108218791166190375239251610750725565519) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanH3_exact : hsum (-q11EdgeS000G025082F01AtanDown ^ 2) 3 3 = q11EdgeS000G025082F01AtanH3 := by
  have hBridge1 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge8 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (-158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F01AtanH3 = N3.frac (144673870433108218791166190375239251610750725565519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_98c3bf90b3362649
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F01AtanH4 = N3.frac (13296753752981495414615135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_19ccfada98bdede0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-158918086602834128089 : Int) * (13296753752981495414615135 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2113094664452872999801151953252476455228027015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH4) = N3.frac (-2113094664452872999801151953252476455228027015) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2113094664452872999801151953252476455228027015 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144673870433108218791166190375239251610750725565519 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH4)) = N3.frac (144673870433108218791166190375239251610750725565519) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144673870433108218791166190375239251610750725565519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144673870433108218791166190375239251610750725565519 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH4)) = q11EdgeS000G025082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F01AtanDown ^ 2) 3 2 q11EdgeS000G025082F01AtanH4 q11EdgeS000G025082F01AtanH3 q11EdgeS000G025082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_579099c186f78284 : q11EdgeS000G025082F01AtanH2 = N3.frac (1224310059418067060922720342442065045670404310233256341230564858656746688813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanH2_exact : hsum (-q11EdgeS000G025082F01AtanDown ^ 2) 2 4 = q11EdgeS000G025082F01AtanH2 := by
  have hBridge1 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge8 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (-158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F01AtanH2 = N3.frac (1224310059418067060922720342442065045670404310233256341230564858656746688813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_579099c186f78284
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F01AtanH3 = N3.frac (144673870433108218791166190375239251610750725565519) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_98c3bf90b3362649
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-158918086602834128089 : Int) * (144673870433108218791166190375239251610750725565519 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-22991294670655895700965114555497159608406060309519349541647767807763191 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH3) = N3.frac (-22991294670655895700965114555497159608406060309519349541647767807763191) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-22991294670655895700965114555497159608406060309519349541647767807763191 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224310059418067060922720342442065045670404310233256341230564858656746688813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH3)) = N3.frac (1224310059418067060922720342442065045670404310233256341230564858656746688813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224310059418067060922720342442065045670404310233256341230564858656746688813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224310059418067060922720342442065045670404310233256341230564858656746688813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH3)) = q11EdgeS000G025082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F01AtanDown ^ 2) 2 3 q11EdgeS000G025082F01AtanH3 q11EdgeS000G025082F01AtanH2 q11EdgeS000G025082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_95867e5079dfd5ef : q11EdgeS000G025082F01AtanH1 = N3.frac (2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanH1_exact : hsum (-q11EdgeS000G025082F01AtanDown ^ 2) 1 5 = q11EdgeS000G025082F01AtanH1 := by
  have hBridge1 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge8 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (-158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F01AtanH1 = N3.frac (2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95867e5079dfd5ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F01AtanH2 = N3.frac (1224310059418067060922720342442065045670404310233256341230564858656746688813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_579099c186f78284
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-158918086602834128089 : Int) * (1224310059418067060922720342442065045670404310233256341230564858656746688813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-194565012051321378321366350139236504391489022631761458127296798713548542658302985805922665368357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH2) = N3.frac (-194565012051321378321366350139236504391489022631761458127296798713548542658302985805922665368357) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-194565012051321378321366350139236504391489022631761458127296798713548542658302985805922665368357 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH2)) = N3.frac (2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH2)) = q11EdgeS000G025082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F01AtanDown ^ 2) 1 4 q11EdgeS000G025082F01AtanH2 q11EdgeS000G025082F01AtanH1 q11EdgeS000G025082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b86ff1a5fb39e4b : q11EdgeS000G025082F01AtanH0 = N3.frac (8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanH0_exact : hsum (-q11EdgeS000G025082F01AtanDown ^ 2) 0 6 = q11EdgeS000G025082F01AtanH0 := by
  have hBridge1 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge8 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (-158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F01AtanH0 = N3.frac (8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b86ff1a5fb39e4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F01AtanH1 = N3.frac (2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_95867e5079dfd5ef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-158918086602834128089 : Int) * (2466870461476599823787928704275693455861732234299302187830705760235950234733981532290715287746376923 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-392030333634911681537070017837520262013605158059599212430673945707925733008524010939242308977495023396459256145455690147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH1) = N3.frac (-392030333634911681537070017837520262013605158059599212430673945707925733008524010939242308977495023396459256145455690147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-392030333634911681537070017837520262013605158059599212430673945707925733008524010939242308977495023396459256145455690147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH1)) = N3.frac (8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F01AtanDown ^ 2)) * q11EdgeS000G025082F01AtanH1)) = q11EdgeS000G025082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F01AtanDown ^ 2) 0 5 q11EdgeS000G025082F01AtanH1 q11EdgeS000G025082F01AtanH0 q11EdgeS000G025082F01AtanH1_exact hBridge33
theorem q11EdgeS000G025082F01AtanP0_exact : (q11EdgeS000G025082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F01AtanP0 := by
  have hBridge1 : q11EdgeS000G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6a24b35698f2744e : q11EdgeS000G025082F01AtanP1 = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanP1_exact : (q11EdgeS000G025082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F01AtanP1 := by
  have hBridge1 : q11EdgeS000G025082F01AtanP1 = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a24b35698f2744e
  have hBridge2 : q11EdgeS000G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge10 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (158918086602834128089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F01AtanP0 * (q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (158918086602834128089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (158918086602834128089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F01AtanP0 * (q11EdgeS000G025082F01AtanDown ^ 2)) = q11EdgeS000G025082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01AtanDown ^ 2) 0 q11EdgeS000G025082F01AtanP0 q11EdgeS000G025082F01AtanP1 q11EdgeS000G025082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_43f2f3f397bc287c : q11EdgeS000G025082F01AtanP2 = N3.frac (25254958249505887986174421296824858791921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanP2_exact : (q11EdgeS000G025082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F01AtanP2 := by
  have hBridge1 : q11EdgeS000G025082F01AtanP2 = N3.frac (25254958249505887986174421296824858791921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43f2f3f397bc287c
  have hBridge2 : q11EdgeS000G025082F01AtanP1 = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a24b35698f2744e
  have hBridge3 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge10 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (158918086602834128089 : Int) * (158918086602834128089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25254958249505887986174421296824858791921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F01AtanP1 * (q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (25254958249505887986174421296824858791921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25254958249505887986174421296824858791921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25254958249505887986174421296824858791921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F01AtanP1 * (q11EdgeS000G025082F01AtanDown ^ 2)) = q11EdgeS000G025082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01AtanDown ^ 2) 1 q11EdgeS000G025082F01AtanP1 q11EdgeS000G025082F01AtanP2 q11EdgeS000G025082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_afbfe6aff1cd65d8 : q11EdgeS000G025082F01AtanP3 = N3.frac (4013469642245936900758213193866201785577923997174241912368969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanP3_exact : (q11EdgeS000G025082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F01AtanP3 := by
  have hBridge1 : q11EdgeS000G025082F01AtanP3 = N3.frac (4013469642245936900758213193866201785577923997174241912368969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_afbfe6aff1cd65d8
  have hBridge2 : q11EdgeS000G025082F01AtanP2 = N3.frac (25254958249505887986174421296824858791921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_43f2f3f397bc287c
  have hBridge3 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge10 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25254958249505887986174421296824858791921 : Int) * (158918086602834128089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4013469642245936900758213193866201785577923997174241912368969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F01AtanP2 * (q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (4013469642245936900758213193866201785577923997174241912368969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4013469642245936900758213193866201785577923997174241912368969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4013469642245936900758213193866201785577923997174241912368969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F01AtanP2 * (q11EdgeS000G025082F01AtanDown ^ 2)) = q11EdgeS000G025082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01AtanDown ^ 2) 2 q11EdgeS000G025082F01AtanP2 q11EdgeS000G025082F01AtanP3 q11EdgeS000G025082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3468e2ebd3b4fa29 : q11EdgeS000G025082F01AtanP4 = N3.frac (637812916184285505940267320820652101583733761819402681017900102325841371574870241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanP4_exact : (q11EdgeS000G025082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F01AtanP4 := by
  have hBridge1 : q11EdgeS000G025082F01AtanP4 = N3.frac (637812916184285505940267320820652101583733761819402681017900102325841371574870241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3468e2ebd3b4fa29
  have hBridge2 : q11EdgeS000G025082F01AtanP3 = N3.frac (4013469642245936900758213193866201785577923997174241912368969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_afbfe6aff1cd65d8
  have hBridge3 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge10 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4013469642245936900758213193866201785577923997174241912368969 : Int) * (158918086602834128089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (637812916184285505940267320820652101583733761819402681017900102325841371574870241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F01AtanP3 * (q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (637812916184285505940267320820652101583733761819402681017900102325841371574870241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (637812916184285505940267320820652101583733761819402681017900102325841371574870241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (637812916184285505940267320820652101583733761819402681017900102325841371574870241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F01AtanP3 * (q11EdgeS000G025082F01AtanDown ^ 2)) = q11EdgeS000G025082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01AtanDown ^ 2) 3 q11EdgeS000G025082F01AtanP3 q11EdgeS000G025082F01AtanP4 q11EdgeS000G025082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f61576a6c0af63fd : q11EdgeS000G025082F01AtanP5 = N3.frac (101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanP5_exact : (q11EdgeS000G025082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F01AtanP5 := by
  have hBridge1 : q11EdgeS000G025082F01AtanP5 = N3.frac (101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f61576a6c0af63fd
  have hBridge2 : q11EdgeS000G025082F01AtanP4 = N3.frac (637812916184285505940267320820652101583733761819402681017900102325841371574870241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3468e2ebd3b4fa29
  have hBridge3 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge10 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (637812916184285505940267320820652101583733761819402681017900102325841371574870241 : Int) * (158918086602834128089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F01AtanP4 * (q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F01AtanP4 * (q11EdgeS000G025082F01AtanDown ^ 2)) = q11EdgeS000G025082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01AtanDown ^ 2) 4 q11EdgeS000G025082F01AtanP4 q11EdgeS000G025082F01AtanP5 q11EdgeS000G025082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_62a4929bdcf7c163 : q11EdgeS000G025082F01AtanP6 = N3.frac (16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanP6_exact : (q11EdgeS000G025082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F01AtanP6 := by
  have hBridge1 : q11EdgeS000G025082F01AtanP6 = N3.frac (16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62a4929bdcf7c163
  have hBridge2 : q11EdgeS000G025082F01AtanP5 = N3.frac (101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f61576a6c0af63fd
  have hBridge3 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12606271717 : Int) * (12606271717 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (158918086602834128089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F01AtanDown ^ 2) = (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanDown) := pow_two q11EdgeS000G025082F01AtanDown
  have hBridge10 : (q11EdgeS000G025082F01AtanDown ^ 2) = N3.frac (158918086602834128089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101360008250580469093425102770107261718062383764554950062144829495041658297595648604739496516548299449 : Int) * (158918086602834128089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F01AtanP5 * (q11EdgeS000G025082F01AtanDown ^ 2)) = N3.frac (16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F01AtanP5 * (q11EdgeS000G025082F01AtanDown ^ 2)) = q11EdgeS000G025082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F01AtanDown ^ 2) 5 q11EdgeS000G025082F01AtanP5 q11EdgeS000G025082F01AtanP6 q11EdgeS000G025082F01AtanP5_exact hBridge19
def q11EdgeS000G025082F01AtanSeries : QI := ⟨((136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Rat) / (3465 * 2 ^ 520)), ((136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G025082F01AtanShifted : QI := ⟨((136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Rat) / (3465 * 2 ^ 520)), ((136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS000G025082F01AtanPositive : QI := ⟨((353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139 : Rat) / (66089630126953125 * 2 ^ 520)), ((353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS000G025082F01AtanValue : QI := ⟨((857251553399 : Rat) / 549755813888), ((107156444175 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_45a96ba28d8320ed : q11EdgeS000G025082F01AtanSeries.lo = N3.frac (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97901eb73f64f8a7 : q11EdgeS000G025082F01AtanSeries.hi = N3.frac (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanSeries_exact : atser q11EdgeS000G025082F01AtanRatio = q11EdgeS000G025082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082F01AtanRatio q11EdgeS000G025082F01AtanDown q11EdgeS000G025082F01AtanUp q11EdgeS000G025082F01AtanH0 q11EdgeS000G025082F01AtanP6 q11EdgeS000G025082F01AtanSeries
    q11EdgeS000G025082F01AtanDown_exact q11EdgeS000G025082F01AtanUp_exact q11EdgeS000G025082F01AtanH0_exact q11EdgeS000G025082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F01AtanDown = N3.frac (12606271717) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082F01AtanUp = N3.frac (6303135859) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082F01AtanH0 = N3.frac (8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b86ff1a5fb39e4b
  have hBridge7 : q11EdgeS000G025082F01AtanP6 = N3.frac (16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_62a4929bdcf7c163
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12606271717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12606271717 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12606271717 : Int) * (8947103797237503351476222860972598624290416966995199872745803996467636084555346215380781906806700090902008031629424608857693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (112789621548178441231407418450267693149385392605168510630557428051095528678578681516097741337122633142039312867636856871626522943768881 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanH0) = N3.frac (112789621548178441231407418450267693149385392605168510630557428051095528678578681516097741337122633142039312867636856871626522943768881) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12606271717 : Int) * (16107938569229728734141795830646278157978375387276012564916030141990381480802927106757516226732086850524181472193594122961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (203061050404454175816793933047464698174237651542226518869637577258892840147486518436729916386221265800150595517489527540860674594037 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanP6) = N3.frac (203061050404454175816793933047464698174237651542226518869637577258892840147486518436729916386221265800150595517489527540860674594037) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (203061050404454175816793933047464698174237651542226518869637577258892840147486518436729916386221265800150595517489527540860674594037 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15620080800342628908984148695958822936479819349402039913049044404530218472883578341286916645093943523088507347499194426220051891849 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanP6) / (13 : Rat)) = N3.frac (15620080800342628908984148695958822936479819349402039913049044404530218472883578341286916645093943523088507347499194426220051891849) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((112789621548178441231407418450267693149385392605168510630557428051095528678578681516097741337122633142039312867636856871626522943768881 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (15620080800342628908984148695958822936479819349402039913049044404530218472883578341286916645093943523088507347499194426220051891849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanH0) - ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanP6) / (13 : Rat))) = N3.frac (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((112789621548178441231407418450267693149385392605168510630557428051095528678578681516097741337122633142039312867636856871626522943768881 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (15620080800342628908984148695958822936479819349402039913049044404530218472883578341286916645093943523088507347499194426220051891849 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (136354285674155462031401476321319498271661352182743557786419128863795490858710815920946047901610344375888550329151861163707146088176403365945673094753032565841 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanH0) + ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanP6) / (13 : Rat))) = N3.frac (136354285674155462031401476321319498271661352182743557786419128863795490858710815920946047901610344375888550329151861163707146088176403365945673094753032565841) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6303135859 : Int) * 1099511627776 - (12606271717 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G025082F01AtanUp - q11EdgeS000G025082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((136354285674155462031401476321319498271661352182743557786419128863795490858710815920946047901610344375888550329151861163707146088176403365945673094753032565841 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanH0) + ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F01AtanUp - q11EdgeS000G025082F01AtanDown)) = N3.frac (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082F01AtanSeries.lo = N3.frac (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45a96ba28d8320ed
  have hBridge52 : q11EdgeS000G025082F01AtanSeries.hi = N3.frac (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97901eb73f64f8a7
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanH0) - ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanP6) / (13 : Rat))) = q11EdgeS000G025082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanH0) + ((q11EdgeS000G025082F01AtanDown * q11EdgeS000G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F01AtanUp - q11EdgeS000G025082F01AtanDown)) = q11EdgeS000G025082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6a3da378e27e9b32 : q11EdgeS000G025082F01AtanShifted.lo = N3.frac (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2a2f60083b9eefb3 : q11EdgeS000G025082F01AtanShifted.hi = N3.frac (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanShifted_exact : atanS q11EdgeS000G025082F01AtanReduced = q11EdgeS000G025082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082F01AtanReduced q11EdgeS000G025082F01AtanRatio q11EdgeS000G025082F01AtanIndex q11EdgeS000G025082F01AtanSeries q11EdgeS000G025082F01AtanShifted
    q11EdgeS000G025082F01AtanIndex_exact q11EdgeS000G025082F01AtanRatio_exact q11EdgeS000G025082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F01AtanSeries.lo = N3.frac (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45a96ba28d8320ed
  have hBridge5 : q11EdgeS000G025082F01AtanSeries.hi = N3.frac (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97901eb73f64f8a7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082F01AtanSeries.lo) = N3.frac (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082F01AtanSeries.hi) = N3.frac (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082F01AtanShifted.lo = N3.frac (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a3da378e27e9b32
  have hBridge17 : q11EdgeS000G025082F01AtanShifted.hi = N3.frac (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a2f60083b9eefb3
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082F01AtanSeries.lo) = q11EdgeS000G025082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082F01AtanSeries.hi) = q11EdgeS000G025082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_763a4261a5d9e886 : q11EdgeS000G025082F01AtanPositive.lo = N3.frac (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2c71fe6b5c17643 : q11EdgeS000G025082F01AtanPositive.hi = N3.frac (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F01AtanPositive_exact : atanP q11EdgeS000G025082F01AtanMagnitude = q11EdgeS000G025082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082F01AtanMagnitude q11EdgeS000G025082F01AtanReduced q11EdgeS000G025082F01AtanShifted q11EdgeS000G025082F01AtanPositive
    q11EdgeS000G025082F01AtanReduced_exact q11EdgeS000G025082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F01AtanMagnitude = N3.frac (19534582321961825315749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (19534582321961825315749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19310611745911825315748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082F01AtanShifted.lo = N3.frac (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a3da378e27e9b32
  have hBridge24 : q11EdgeS000G025082F01AtanShifted.hi = N3.frac (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a2f60083b9eefb3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (136354285684972320758246389403056732672894673432162450350753253901522469723812728995956535775327205023003550009220661480042820036509130601674407003339328025681 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F01AtanShifted.hi) = N3.frac (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (136354285674155462031401368074159551897243012922593094791776179058647399502574218491068324507196327292690645210819510662678531084820485196528299389793422052271 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F01AtanShifted.lo) = N3.frac (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082F01AtanPositive.lo = N3.frac (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_763a4261a5d9e886
  have hBridge46 : q11EdgeS000G025082F01AtanPositive.hi = N3.frac (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2c71fe6b5c17643
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F01AtanShifted.hi) = q11EdgeS000G025082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F01AtanShifted.lo) = q11EdgeS000G025082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082F01AtanValue_exact : atanI q11EdgeS000G025082F01AtanArgument = q11EdgeS000G025082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082F01AtanArgument q11EdgeS000G025082F01AtanMagnitude q11EdgeS000G025082F01AtanPositive q11EdgeS000G025082F01AtanValue
    q11EdgeS000G025082F01AtanMagnitude_exact q11EdgeS000G025082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F01AtanArgument = N3.frac (19534582321961825315749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (19534582321961825315749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534582321961825315749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F01AtanPositive.lo = N3.frac (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_763a4261a5d9e886
  have hBridge10 : q11EdgeS000G025082F01AtanPositive.hi = N3.frac (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2c71fe6b5c17643
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1714503106798 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159205971760570791188399033997458360189726643872326069142601440076458561567140710894756788895697048242835234616552981158347042973278068277931433554245856172316365288441380864 rfl
  have hInt13 : (353728063449444844346524975787069090328194161442091613724162175265108064422980399093495561067250056823475016439665837601885353143874567059611137327075474331735662947332745139 : Int) * 1099511627776 < ((1714503106798 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67639997366631840403515011992694261058886649918458320768590651732603510523703235758653828502488109847721212593486931762591712905351789460664233407697900627683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS000G025082F01AtanPositive.lo) = N3.frac (1714503106798) 1099511627776 := root129_rdn_cert (1714503106798 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1714503106800 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159205973007671965143252829902581324681311452852420625033552031609033782027771361977314674088761657578043035397842677701137740109731240629549024505582542980452188709084725247 rfl
  have hInt17 : (353728063449651159554698943740937547882661980201659101904390857938187868906968551601660595916308457421654348747207322451812399314092411990982686491553651429064543686927620173 : Int) * 1099511627776 ≤ (1714503106800 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67639996119530666448661216087571296567301840938363764877640060200028290063072584676095943309423500512513411812197235219801015768898617109046642456361213819547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS000G025082F01AtanPositive.hi) = N3.frac (1714503106800) 1099511627776 := root129_rup_cert (1714503106800 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082F01AtanValue.lo = N3.frac (857251553399) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G025082F01AtanValue.hi = N3.frac (107156444175) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714503106798 : Int) * 549755813888 = (857251553399 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082F01AtanPositive.lo) = q11EdgeS000G025082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714503106800 : Int) * 68719476736 = (107156444175 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082F01AtanPositive.hi) = q11EdgeS000G025082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082F01 : EV := ⟨⟨((1633072285835 : Rat) / 1099511627776), ((816536142921 : Rat) / 549755813888)⟩, ⟨((1498009394797 : Rat) / 1099511627776), ((2996018789597 : Rat) / 2199023255552)⟩, ⟨((857251553399 : Rat) / 549755813888), ((107156444175 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS000G025082F01AtU_exact : edge q11EdgeS000G025082F01U q11EdgeS000G025082Y = q11EdgeS000G025082F01 := by
  refine q11Edge082_exact q11EdgeS000G025082F01U q11EdgeS000G025082Y q11EdgeS000G025082F01LogArgument q11EdgeS000G025082F01AtanArgument q11EdgeS000G025082F01LogValue q11EdgeS000G025082F01AtanValue q11EdgeS000G025082F01
    q11EdgeS000G025082F01LogArgument_exact q11EdgeS000G025082F01AtanArgument_exact q11EdgeS000G025082F01LogValue_exact q11EdgeS000G025082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F01U = N3.frac (19534582321961825315749) (5001913114507205005000) := rfl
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
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (19534582321961825315749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19534582321961825315749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082F01LogValue.lo = N3.frac (1498009394797) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G025082F01LogValue.hi = N3.frac (2996018789597) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1498009394797 : Int) * (1099511627776 : Int) = (1498009394797 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.lo) = N3.frac (1498009394797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2996018789597 : Int) * (2199023255552 : Int) = (2996018789597 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.hi) = N3.frac (2996018789597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082F01AtanValue.lo = N3.frac (857251553399) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G025082F01AtanValue.hi = N3.frac (107156444175) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1498009394797 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (398497767021 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.lo) - (1 : Rat)) = N3.frac (398497767021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19534582321961825315749 : Int) * (398497767021 : Int) * (5499661630525938855127684218880000 : Int) = (7784487434989688676331244764113729 : Int) * 5001913114507205005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.lo) - (1 : Rat))) = N3.frac (7784487434989688676331244764113729) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (857251553399 : Int) * (4296610648848389730568503296 : Int) = (299998631616455258584296875 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082F01AtanValue.lo) = N3.frac (299998631616455258584296875) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7784487434989688676331244764113729 : Int) * 4296610648848389730568503296 + (299998631616455258584296875 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (8168485683458751407319144764113729 : Int) * 5499661630525938855127684218880000 * 4296610648848389730568503296 := rfl
  have hBridge57 : ((q11EdgeS000G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F01AtanValue.lo)) = N3.frac (8168485683458751407319144764113729) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2996018789597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (796995534045 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.hi) - (1 : Rat)) = N3.frac (796995534045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19534582321961825315749 : Int) * (796995534045 : Int) * (2199864652210375542051073687552000 : Int) = (3113794974007596219925675000834941 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.hi) - (1 : Rat))) = N3.frac (3113794974007596219925675000834941) (2199864652210375542051073687552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537076331106048716321062912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (107156444175 : Int) * (537076331106048716321062912 : Int) = (37499828952100651576171875 : Int) * 1000382622901441001 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082F01AtanValue.hi) = N3.frac (37499828952100651576171875) (537076331106048716321062912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537076331106048716321062912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3113794974007596219925675000834941 : Int) * 537076331106048716321062912 + (37499828952100651576171875 : Int) * 2199864652210375542051073687552000) * (2199864652210375542051073687552000 : Int) = (3267394273395400488781675000834941 : Int) * 2199864652210375542051073687552000 * 537076331106048716321062912 := rfl
  have hBridge77 : ((q11EdgeS000G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F01AtanValue.hi)) = N3.frac (3267394273395400488781675000834941) (2199864652210375542051073687552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1633072285835 : Int) * 5499661630525938855127684218880000 ≤ (8168485683458751407319144764113729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2645458211193481802455659214536704 rfl
  have hInt80 : (8168485683458751407319144764113729 : Int) * 1099511627776 < ((1633072285835 : Int)+1) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2854203419332457052672025004343295 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F01AtanValue.lo))) = N3.frac (1633072285835) 1099511627776 := root129_rdn_cert (1633072285835 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199864652210375542051073687552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1633072285842 : Int)-1) * 2199864652210375542051073687552000 < (3267394273395400488781675000834941 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 943102217379182748958470455689215 rfl
  have hInt84 : (3267394273395400488781675000834941 : Int) * 1099511627776 ≤ (1633072285842 : Int) * 2199864652210375542051073687552000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1256762434831192793092603231862784 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F01AtanValue.hi))) = N3.frac (1633072285842) 1099511627776 := root129_rup_cert (1633072285842 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082F01.g.lo = N3.frac (1633072285835) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1633072285835 : Int) * 1099511627776 = (1633072285835 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F01AtanValue.lo))) = q11EdgeS000G025082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082F01.g.hi = N3.frac (816536142921) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1633072285842 : Int) * 549755813888 = (816536142921 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F01AtanValue.hi))) = q11EdgeS000G025082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082F01.l.lo = N3.frac (1498009394797) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1498009394797 : Int) * 1099511627776 = (1498009394797 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.lo) = q11EdgeS000G025082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082F01.l.hi = N3.frac (2996018789597) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2996018789597 : Int) * 2199023255552 = (2996018789597 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F01LogValue.hi) = q11EdgeS000G025082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082F01.a.lo = N3.frac (857251553399) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857251553399 : Int) * 549755813888 = (857251553399 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G025082F01AtanValue.lo = q11EdgeS000G025082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082F01.a.hi = N3.frac (107156444175) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107156444175 : Int) * 68719476736 = (107156444175 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS000G025082F01AtanValue.hi = q11EdgeS000G025082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082F01_exact : edge (q11EdgeS000G025082X + frequencyEdge 1) q11EdgeS000G025082Y = q11EdgeS000G025082F01 := by
  rw [q11EdgeS000G025082F01U_exact]
  exact q11EdgeS000G025082F01AtU_exact

end Li2Lean.P0.Q11Data
end
