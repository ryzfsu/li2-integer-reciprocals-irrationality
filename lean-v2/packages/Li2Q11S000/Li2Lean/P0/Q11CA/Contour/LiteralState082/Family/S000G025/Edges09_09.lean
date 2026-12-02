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
def q11EdgeS000G025082F00U : Rat := ((14532669207454620310749 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082F00LogArgument : Rat := ((211248637112235870864606706439031517324941001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082F00AtanArgument : Rat := ((14532669207454620310749 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082F00U_exact : q11EdgeS000G025082X + frequencyEdge 0 = q11EdgeS000G025082F00U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 2 + (1 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (14532669207454620310749 : Int) * 5001913114507205005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G025082X + frequencyEdge 0) = N3.frac (14532669207454620310749) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082F00U = N3.frac (14532669207454620310749) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532669207454620310749 : Int) * 5001913114507205005000 = (14532669207454620310749 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X + frequencyEdge 0) = q11EdgeS000G025082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082F00LogArgument_exact : q11EdgeS000G025082F00U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082F00LogArgument := by
  have hBridge1 : q11EdgeS000G025082F00U = N3.frac (14532669207454620310749) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532669207454620310749 : Int) * (14532669207454620310749 : Int) * (25019134805079167728249128057097050025000000 : Int) = (211198474293299702031004206439031517324941001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082F00U * q11EdgeS000G025082F00U) = N3.frac (211198474293299702031004206439031517324941001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00U ^ 2) = (q11EdgeS000G025082F00U * q11EdgeS000G025082F00U) := pow_two q11EdgeS000G025082F00U
  have hBridge8 : (q11EdgeS000G025082F00U ^ 2) = N3.frac (211198474293299702031004206439031517324941001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211198474293299702031004206439031517324941001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (211248637112235870864606706439031517324941001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082F00U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (211248637112235870864606706439031517324941001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082F00LogArgument = N3.frac (211248637112235870864606706439031517324941001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211248637112235870864606706439031517324941001 : Int) * 25019134805079167728249128057097050025000000 = (211248637112235870864606706439031517324941001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082F00U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082F00AtanArgument_exact : q11EdgeS000G025082F00U / q11EdgeS000G025082Y = q11EdgeS000G025082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G025082F00U = N3.frac (14532669207454620310749) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532669207454620310749 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (14532669207454620310749 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082F00U / q11EdgeS000G025082Y) = N3.frac (14532669207454620310749) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082F00AtanArgument = N3.frac (14532669207454620310749) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14532669207454620310749 : Int) * 223970576050000000000 = (14532669207454620310749 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082F00U / q11EdgeS000G025082Y) = q11EdgeS000G025082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082F00LogK : Int := 3
def q11EdgeS000G025082F00LogDown : Rat := ((1160463454603 : Rat) / 1099511627776)
def q11EdgeS000G025082F00LogUp : Rat := ((290115863651 : Rat) / 274877906944)
def q11EdgeS000G025082F00LogY : Rat := ((60951826827 : Rat) / 2259975082379)
theorem q11EdgeS000G025082F00LogK_exact : logRed q11EdgeS000G025082F00LogArgument = q11EdgeS000G025082F00LogK := by
  have hBridge1 : q11EdgeS000G025082F00LogArgument = N3.frac (211248637112235870864606706439031517324941001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3664217565567541488621190825780445006059001 : Int) * 211248637112235870864606706439031517324941001 + (-30938758387908552987414959470376458282043194 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082F00LogArgument.num = (211248637112235870864606706439031517324941001 : Int) ∧ q11EdgeS000G025082F00LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (3664217565567541488621190825780445006059001) (-30938758387908552987414959470376458282043194) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211248637112235870864606706439031517324941001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211248637112235870864606706439031517324941001 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211248637112235870864606706439031517324941001 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200153078440633341825993024456776400200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211248637112235870864606706439031517324941001 : Int) * 1 * (200153078440633341825993024456776400200000000 : Int) = (211248637112235870864606706439031517324941001 : Int) * 25019134805079167728249128057097050025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082F00LogArgument / pow2z (3 : Int)) = N3.frac (211248637112235870864606706439031517324941001) (200153078440633341825993024456776400200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200153078440633341825993024456776400200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200153078440633341825993024456776400199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211248637112235870864606706439031517324941001 : Int) * 3 ≤ (4 : Int) * 200153078440633341825993024456776400200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166866402425825754710151978510011048825176997 rfl
  have hBridge42 : (q11EdgeS000G025082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200153078440633341825993024456776400200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200153078440633341825993024456776400199999999 rfl
  have hInt45 : (2 : Int) * 200153078440633341825993024456776400200000000 ≤ (211248637112235870864606706439031517324941001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233439754455440928941834070403541751574823003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G025082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211248637112235870864606706439031517324941001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G025082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G025082F00LogDown_exact : rdn (q11EdgeS000G025082F00LogArgument / pow2z q11EdgeS000G025082F00LogK) = q11EdgeS000G025082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogArgument = N3.frac (211248637112235870864606706439031517324941001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200153078440633341825993024456776400200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211248637112235870864606706439031517324941001 : Int) * 1 * (200153078440633341825993024456776400200000000 : Int) = (211248637112235870864606706439031517324941001 : Int) * 25019134805079167728249128057097050025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F00LogArgument / pow2z q11EdgeS000G025082F00LogK) = N3.frac (211248637112235870864606706439031517324941001) (200153078440633341825993024456776400200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200153078440633341825993024456776400200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160463454603 : Int) * 200153078440633341825993024456776400200000000 ≤ (211248637112235870864606706439031517324941001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93378278544215040734715285698565012072843776 rfl
  have hInt18 : (211248637112235870864606706439031517324941001 : Int) * 1099511627776 < ((1160463454603 : Int)+1) * 200153078440633341825993024456776400200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106774799896418301091277738758211388127156223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082F00LogArgument / pow2z q11EdgeS000G025082F00LogK)) = N3.frac (1160463454603) 1099511627776 := root129_rdn_cert (1160463454603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F00LogDown = N3.frac (1160463454603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160463454603 : Int) * 1099511627776 = (1160463454603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082F00LogArgument / pow2z q11EdgeS000G025082F00LogK)) = q11EdgeS000G025082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F00LogUp_exact : rup (q11EdgeS000G025082F00LogArgument / pow2z q11EdgeS000G025082F00LogK) = q11EdgeS000G025082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G025082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G025082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogArgument = N3.frac (211248637112235870864606706439031517324941001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200153078440633341825993024456776400200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211248637112235870864606706439031517324941001 : Int) * 1 * (200153078440633341825993024456776400200000000 : Int) = (211248637112235870864606706439031517324941001 : Int) * 25019134805079167728249128057097050025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F00LogArgument / pow2z q11EdgeS000G025082F00LogK) = N3.frac (211248637112235870864606706439031517324941001) (200153078440633341825993024456776400200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200153078440633341825993024456776400200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160463454604 : Int)-1) * 200153078440633341825993024456776400200000000 < (211248637112235870864606706439031517324941001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93378278544215040734715285698565012072843775 rfl
  have hInt18 : (211248637112235870864606706439031517324941001 : Int) * 1099511627776 ≤ (1160463454604 : Int) * 200153078440633341825993024456776400200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106774799896418301091277738758211388127156224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082F00LogArgument / pow2z q11EdgeS000G025082F00LogK)) = N3.frac (1160463454604) 1099511627776 := root129_rup_cert (1160463454604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082F00LogUp = N3.frac (290115863651) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160463454604 : Int) * 274877906944 = (290115863651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082F00LogArgument / pow2z q11EdgeS000G025082F00LogK)) = q11EdgeS000G025082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082F00LogY_exact : logCoordinate q11EdgeS000G025082F00LogDown = q11EdgeS000G025082F00LogY := by
  have hBridge1 : q11EdgeS000G025082F00LogDown = N3.frac (1160463454603) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160463454603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60951826827 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082F00LogDown - (1 : Rat)) = N3.frac (60951826827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160463454603 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259975082379 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082F00LogDown + (1 : Rat)) = N3.frac (2259975082379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60951826827 : Int) * 1099511627776 * (2259975082379 : Int) = (60951826827 : Int) * 1099511627776 * (2259975082379 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082F00LogDown - (1 : Rat)) / (q11EdgeS000G025082F00LogDown + (1 : Rat))) = N3.frac (60951826827) (2259975082379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082F00LogDown = ((q11EdgeS000G025082F00LogDown - (1 : Rat)) / (q11EdgeS000G025082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082F00LogDown = N3.frac (60951826827) (2259975082379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt23 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60951826827 : Int) * 2259975082379 = (60951826827 : Int) * 2259975082379 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082F00LogDown = q11EdgeS000G025082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082F00LogH0 : Rat := ((191207327315081752911816481475113045685612100355605381796506450105790819850028073764375019101931931402665205392862203882419316 : Rat) / 191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055)
def q11EdgeS000G025082F00LogH1 : Rat := ((37443935931660426220641308698034510896513863326450404916428561612855233978400149881886890374466278327 : Rat) / 112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565)
def q11EdgeS000G025082F00LogH2 : Rat := ((1466358977380940549087503047062255559171075354438624520847799724785119140256 : Rat) / 7327985382434390850058415621666079607193983302935268539146037370027204744655)
def q11EdgeS000G025082F00LogH3 : Rat := ((41016162544693679192838867013152373018717025766785 : Rat) / 286950699915973755576395498351544191176618904017691)
def q11EdgeS000G025082F00LogH4 : Rat := ((56215797229455583571287412 : Rat) / 505641249924422815793664459)
def q11EdgeS000G025082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F00LogP1 : Rat := ((3715125193548596887929 : Rat) / 5107487372973967836299641)
def q11EdgeS000G025082F00LogP2 : Rat := ((13802155203739499487593809536039383785909041 : Rat) / 26086427265088523234217772577413108288783536728881)
def q11EdgeS000G025082F00LogP3 : Rat := ((51276734522680481747054895120289610199143165938898474894864866089 : Rat) / 133236097862443470001062102212110538312617878235186700711746134000494631721)
def q11EdgeS000G025082F00LogP4 : Rat := ((190499488268113344610164323969025500731102891053823661527598627031422481176426725539681 : Rat) / 680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161)
def q11EdgeS000G025082F00LogP5 : Rat := ((707729448222983251556666270664512063256269800321118564208708920026632915379162754638360688711005819599410649 : Rat) / 3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201)
def q11EdgeS000G025082F00LogP6 : Rat := ((2629303503309452332266064280295362078136371255101735470285114507975892652853798058177736489099280100432454585136024932483902155921 : Rat) / 17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841)
theorem q11EdgeS000G025082F00LogH6_exact : hsum (q11EdgeS000G025082F00LogY ^ 2) 6 0 = q11EdgeS000G025082F00LogH6 := by
  have hBridge1 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt2 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge6 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge8 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082F00LogH5_exact : hsum (q11EdgeS000G025082F00LogY ^ 2) 5 1 = q11EdgeS000G025082F00LogH5 := by
  have hBridge1 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt2 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge6 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge8 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3715125193548596887929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5107487372973967836299641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH6)) = q11EdgeS000G025082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 5 0 q11EdgeS000G025082F00LogH6 q11EdgeS000G025082F00LogH5 q11EdgeS000G025082F00LogH6_exact hBridge32
theorem q11EdgeS000G025082F00LogH4_exact : hsum (q11EdgeS000G025082F00LogY ^ 2) 4 2 = q11EdgeS000G025082F00LogH4 := by
  have hBridge1 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt2 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge6 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge8 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogH4 = N3.frac (56215797229455583571287412) (505641249924422815793664459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56182361102713646199296051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3715125193548596887929 : Int) * (1 : Int) * (56182361102713646199296051 : Int) = (3715125193548596887929 : Int) * 5107487372973967836299641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH5) = N3.frac (3715125193548596887929) (56182361102713646199296051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56182361102713646199296051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505641249924422815793664459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56182361102713646199296051 + (3715125193548596887929 : Int) * 9) * (505641249924422815793664459 : Int) = (56215797229455583571287412 : Int) * 9 * 56182361102713646199296051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH5)) = N3.frac (56215797229455583571287412) (505641249924422815793664459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505641249924422815793664459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505641249924422815793664459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56215797229455583571287412 : Int) * 505641249924422815793664459 = (56215797229455583571287412 : Int) * 505641249924422815793664459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH5)) = q11EdgeS000G025082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 4 1 q11EdgeS000G025082F00LogH5 q11EdgeS000G025082F00LogH4 q11EdgeS000G025082F00LogH5_exact hBridge32
theorem q11EdgeS000G025082F00LogH3_exact : hsum (q11EdgeS000G025082F00LogY ^ 2) 3 3 = q11EdgeS000G025082F00LogH3 := by
  have hBridge1 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt2 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge6 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge8 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogH3 = N3.frac (41016162544693679192838867013152373018717025766785) (286950699915973755576395498351544191176618904017691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F00LogH4 = N3.frac (56215797229455583571287412) (505641249924422815793664459) := rfl
  have hInt19 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505641249924422815793664459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286950699915973755576395498351544191176618904017691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3715125193548596887929 : Int) * (56215797229455583571287412 : Int) * (286950699915973755576395498351544191176618904017691 : Int) = (23205413840285539068081534360345707771468049972 : Int) * 5107487372973967836299641 * 505641249924422815793664459 := rfl
  have hBridge23 : ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH4) = N3.frac (23205413840285539068081534360345707771468049972) (286950699915973755576395498351544191176618904017691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286950699915973755576395498351544191176618904017691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286950699915973755576395498351544191176618904017691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286950699915973755576395498351544191176618904017691 + (23205413840285539068081534360345707771468049972 : Int) * 7) * (286950699915973755576395498351544191176618904017691 : Int) = (41016162544693679192838867013152373018717025766785 : Int) * 7 * 286950699915973755576395498351544191176618904017691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH4)) = N3.frac (41016162544693679192838867013152373018717025766785) (286950699915973755576395498351544191176618904017691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286950699915973755576395498351544191176618904017691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286950699915973755576395498351544191176618904017691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41016162544693679192838867013152373018717025766785 : Int) * 286950699915973755576395498351544191176618904017691 = (41016162544693679192838867013152373018717025766785 : Int) * 286950699915973755576395498351544191176618904017691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH4)) = q11EdgeS000G025082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 3 2 q11EdgeS000G025082F00LogH4 q11EdgeS000G025082F00LogH3 q11EdgeS000G025082F00LogH4_exact hBridge32
theorem q11EdgeS000G025082F00LogH2_exact : hsum (q11EdgeS000G025082F00LogY ^ 2) 2 4 = q11EdgeS000G025082F00LogH2 := by
  have hBridge1 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt2 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge6 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge8 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogH2 = N3.frac (1466358977380940549087503047062255559171075354438624520847799724785119140256) (7327985382434390850058415621666079607193983302935268539146037370027204744655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F00LogH3 = N3.frac (41016162544693679192838867013152373018717025766785) (286950699915973755576395498351544191176618904017691) := rfl
  have hInt19 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (286950699915973755576395498351544191176618904017691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465597076486878170011683124333215921438796660587053707829207474005440948931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3715125193548596887929 : Int) * (41016162544693679192838867013152373018717025766785 : Int) * (1465597076486878170011683124333215921438796660587053707829207474005440948931 : Int) = (152380178812475815163984545807927546455738770314162603718450155935638265 : Int) * 5107487372973967836299641 * 286950699915973755576395498351544191176618904017691 := rfl
  have hBridge23 : ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH3) = N3.frac (152380178812475815163984545807927546455738770314162603718450155935638265) (1465597076486878170011683124333215921438796660587053707829207474005440948931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1465597076486878170011683124333215921438796660587053707829207474005440948931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7327985382434390850058415621666079607193983302935268539146037370027204744655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1465597076486878170011683124333215921438796660587053707829207474005440948931 + (152380178812475815163984545807927546455738770314162603718450155935638265 : Int) * 5) * (7327985382434390850058415621666079607193983302935268539146037370027204744655 : Int) = (1466358977380940549087503047062255559171075354438624520847799724785119140256 : Int) * 5 * 1465597076486878170011683124333215921438796660587053707829207474005440948931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH3)) = N3.frac (1466358977380940549087503047062255559171075354438624520847799724785119140256) (7327985382434390850058415621666079607193983302935268539146037370027204744655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7327985382434390850058415621666079607193983302935268539146037370027204744655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7327985382434390850058415621666079607193983302935268539146037370027204744655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1466358977380940549087503047062255559171075354438624520847799724785119140256 : Int) * 7327985382434390850058415621666079607193983302935268539146037370027204744655 = (1466358977380940549087503047062255559171075354438624520847799724785119140256 : Int) * 7327985382434390850058415621666079607193983302935268539146037370027204744655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH3)) = q11EdgeS000G025082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 2 3 q11EdgeS000G025082F00LogH3 q11EdgeS000G025082F00LogH2 q11EdgeS000G025082F00LogH3_exact hBridge32
theorem q11EdgeS000G025082F00LogH1_exact : hsum (q11EdgeS000G025082F00LogY ^ 2) 1 5 = q11EdgeS000G025082F00LogH1 := by
  have hBridge1 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt2 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge6 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge8 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogH1 = N3.frac (37443935931660426220641308698034510896513863326450404916428561612855233978400149881886890374466278327) (112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F00LogH2 = N3.frac (1466358977380940549087503047062255559171075354438624520847799724785119140256) (7327985382434390850058415621666079607193983302935268539146037370027204744655) := rfl
  have hInt19 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7327985382434390850058415621666079607193983302935268539146037370027204744655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37427592810121463952550724186174650039815050059034834306476481829279813635382682646532884573473168855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3715125193548596887929 : Int) * (1466358977380940549087503047062255559171075354438624520847799724785119140256 : Int) * (37427592810121463952550724186174650039815050059034834306476481829279813635382682646532884573473168855 : Int) = (5447707179654089363528170619953618899604422471856869984026594525140114339155745118001933664369824 : Int) * 5107487372973967836299641 * 7327985382434390850058415621666079607193983302935268539146037370027204744655 := rfl
  have hBridge23 : ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH2) = N3.frac (5447707179654089363528170619953618899604422471856869984026594525140114339155745118001933664369824) (37427592810121463952550724186174650039815050059034834306476481829279813635382682646532884573473168855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37427592810121463952550724186174650039815050059034834306476481829279813635382682646532884573473168855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37427592810121463952550724186174650039815050059034834306476481829279813635382682646532884573473168855 + (5447707179654089363528170619953618899604422471856869984026594525140114339155745118001933664369824 : Int) * 3) * (112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565 : Int) = (37443935931660426220641308698034510896513863326450404916428561612855233978400149881886890374466278327 : Int) * 3 * 37427592810121463952550724186174650039815050059034834306476481829279813635382682646532884573473168855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH2)) = N3.frac (37443935931660426220641308698034510896513863326450404916428561612855233978400149881886890374466278327) (112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37443935931660426220641308698034510896513863326450404916428561612855233978400149881886890374466278327 : Int) * 112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565 = (37443935931660426220641308698034510896513863326450404916428561612855233978400149881886890374466278327 : Int) * 112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH2)) = q11EdgeS000G025082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 1 4 q11EdgeS000G025082F00LogH2 q11EdgeS000G025082F00LogH1 q11EdgeS000G025082F00LogH2_exact hBridge32
theorem q11EdgeS000G025082F00LogH0_exact : hsum (q11EdgeS000G025082F00LogY ^ 2) 0 6 = q11EdgeS000G025082F00LogH0 := by
  have hBridge1 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt2 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge6 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge8 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082F00LogH0 = N3.frac (191207327315081752911816481475113045685612100355605381796506450105790819850028073764375019101931931402665205392862203882419316) (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082F00LogH1 = N3.frac (37443935931660426220641308698034510896513863326450404916428561612855233978400149881886890374466278327) (112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565) := rfl
  have hInt19 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3715125193548596887929 : Int) * (37443935931660426220641308698034510896513863326450404916428561612855233978400149881886890374466278327 : Int) * (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 : Int) = (46369636575110400832448024535602524689798400331574609255390114919995274213708742980574473546026393175800992615182313538261 : Int) * 5107487372973967836299641 * 112282778430364391857652172558523950119445150177104502919429445487839440906148047939598653720419506565 := rfl
  have hBridge23 : ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH1) = N3.frac (46369636575110400832448024535602524689798400331574609255390114919995274213708742980574473546026393175800992615182313538261) (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 + (46369636575110400832448024535602524689798400331574609255390114919995274213708742980574473546026393175800992615182313538261 : Int) * 1) * (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 : Int) = (191207327315081752911816481475113045685612100355605381796506450105790819850028073764375019101931931402665205392862203882419316 : Int) * 1 * 191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH1)) = N3.frac (191207327315081752911816481475113045685612100355605381796506450105790819850028073764375019101931931402665205392862203882419316) (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191207327315081752911816481475113045685612100355605381796506450105790819850028073764375019101931931402665205392862203882419316 : Int) * 191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 = (191207327315081752911816481475113045685612100355605381796506450105790819850028073764375019101931931402665205392862203882419316 : Int) * 191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082F00LogY ^ 2) * q11EdgeS000G025082F00LogH1)) = q11EdgeS000G025082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 0 5 q11EdgeS000G025082F00LogH1 q11EdgeS000G025082F00LogH0 q11EdgeS000G025082F00LogH1_exact hBridge32
theorem q11EdgeS000G025082F00LogP0_exact : (q11EdgeS000G025082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F00LogP0 := by
  have hBridge1 : q11EdgeS000G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082F00LogP1_exact : (q11EdgeS000G025082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F00LogP1 := by
  have hBridge1 : q11EdgeS000G025082F00LogP1 = N3.frac (3715125193548596887929) (5107487372973967836299641) := rfl
  have hBridge2 : q11EdgeS000G025082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt4 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge8 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge10 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3715125193548596887929 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 1 * 5107487372973967836299641 := rfl
  have hBridge15 : (q11EdgeS000G025082F00LogP0 * (q11EdgeS000G025082F00LogY ^ 2)) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3715125193548596887929 : Int) * 5107487372973967836299641 = (3715125193548596887929 : Int) * 5107487372973967836299641 := rfl
  have hBridge19 : (q11EdgeS000G025082F00LogP0 * (q11EdgeS000G025082F00LogY ^ 2)) = q11EdgeS000G025082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 0 q11EdgeS000G025082F00LogP0 q11EdgeS000G025082F00LogP1 q11EdgeS000G025082F00LogP0_exact hBridge19
theorem q11EdgeS000G025082F00LogP2_exact : (q11EdgeS000G025082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F00LogP2 := by
  have hBridge1 : q11EdgeS000G025082F00LogP2 = N3.frac (13802155203739499487593809536039383785909041) (26086427265088523234217772577413108288783536728881) := rfl
  have hBridge2 : q11EdgeS000G025082F00LogP1 = N3.frac (3715125193548596887929) (5107487372973967836299641) := rfl
  have hBridge3 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt4 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge8 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge10 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge9.trans hBridge8
  have hInt11 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26086427265088523234217772577413108288783536728881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3715125193548596887929 : Int) * (3715125193548596887929 : Int) * (26086427265088523234217772577413108288783536728881 : Int) = (13802155203739499487593809536039383785909041 : Int) * 5107487372973967836299641 * 5107487372973967836299641 := rfl
  have hBridge15 : (q11EdgeS000G025082F00LogP1 * (q11EdgeS000G025082F00LogY ^ 2)) = N3.frac (13802155203739499487593809536039383785909041) (26086427265088523234217772577413108288783536728881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26086427265088523234217772577413108288783536728881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26086427265088523234217772577413108288783536728881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13802155203739499487593809536039383785909041 : Int) * 26086427265088523234217772577413108288783536728881 = (13802155203739499487593809536039383785909041 : Int) * 26086427265088523234217772577413108288783536728881 := rfl
  have hBridge19 : (q11EdgeS000G025082F00LogP1 * (q11EdgeS000G025082F00LogY ^ 2)) = q11EdgeS000G025082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 1 q11EdgeS000G025082F00LogP1 q11EdgeS000G025082F00LogP2 q11EdgeS000G025082F00LogP1_exact hBridge19
theorem q11EdgeS000G025082F00LogP3_exact : (q11EdgeS000G025082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F00LogP3 := by
  have hBridge1 : q11EdgeS000G025082F00LogP3 = N3.frac (51276734522680481747054895120289610199143165938898474894864866089) (133236097862443470001062102212110538312617878235186700711746134000494631721) := rfl
  have hBridge2 : q11EdgeS000G025082F00LogP2 = N3.frac (13802155203739499487593809536039383785909041) (26086427265088523234217772577413108288783536728881) := rfl
  have hBridge3 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt4 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge8 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge10 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge9.trans hBridge8
  have hInt11 : (26086427265088523234217772577413108288783536728881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133236097862443470001062102212110538312617878235186700711746134000494631721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13802155203739499487593809536039383785909041 : Int) * (3715125193548596887929 : Int) * (133236097862443470001062102212110538312617878235186700711746134000494631721 : Int) = (51276734522680481747054895120289610199143165938898474894864866089 : Int) * 26086427265088523234217772577413108288783536728881 * 5107487372973967836299641 := rfl
  have hBridge15 : (q11EdgeS000G025082F00LogP2 * (q11EdgeS000G025082F00LogY ^ 2)) = N3.frac (51276734522680481747054895120289610199143165938898474894864866089) (133236097862443470001062102212110538312617878235186700711746134000494631721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133236097862443470001062102212110538312617878235186700711746134000494631721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133236097862443470001062102212110538312617878235186700711746134000494631721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51276734522680481747054895120289610199143165938898474894864866089 : Int) * 133236097862443470001062102212110538312617878235186700711746134000494631721 = (51276734522680481747054895120289610199143165938898474894864866089 : Int) * 133236097862443470001062102212110538312617878235186700711746134000494631721 := rfl
  have hBridge19 : (q11EdgeS000G025082F00LogP2 * (q11EdgeS000G025082F00LogY ^ 2)) = q11EdgeS000G025082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 2 q11EdgeS000G025082F00LogP2 q11EdgeS000G025082F00LogP3 q11EdgeS000G025082F00LogP2_exact hBridge19
theorem q11EdgeS000G025082F00LogP4_exact : (q11EdgeS000G025082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F00LogP4 := by
  have hBridge1 : q11EdgeS000G025082F00LogP4 = N3.frac (190499488268113344610164323969025500731102891053823661527598627031422481176426725539681) (680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161) := rfl
  have hBridge2 : q11EdgeS000G025082F00LogP3 = N3.frac (51276734522680481747054895120289610199143165938898474894864866089) (133236097862443470001062102212110538312617878235186700711746134000494631721) := rfl
  have hBridge3 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt4 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge8 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge10 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge9.trans hBridge8
  have hInt11 : (133236097862443470001062102212110538312617878235186700711746134000494631721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51276734522680481747054895120289610199143165938898474894864866089 : Int) * (3715125193548596887929 : Int) * (680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161 : Int) = (190499488268113344610164323969025500731102891053823661527598627031422481176426725539681 : Int) * 133236097862443470001062102212110538312617878235186700711746134000494631721 * 5107487372973967836299641 := rfl
  have hBridge15 : (q11EdgeS000G025082F00LogP3 * (q11EdgeS000G025082F00LogY ^ 2)) = N3.frac (190499488268113344610164323969025500731102891053823661527598627031422481176426725539681) (680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190499488268113344610164323969025500731102891053823661527598627031422481176426725539681 : Int) * 680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161 = (190499488268113344610164323969025500731102891053823661527598627031422481176426725539681 : Int) * 680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161 := rfl
  have hBridge19 : (q11EdgeS000G025082F00LogP3 * (q11EdgeS000G025082F00LogY ^ 2)) = q11EdgeS000G025082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 3 q11EdgeS000G025082F00LogP3 q11EdgeS000G025082F00LogP4 q11EdgeS000G025082F00LogP3_exact hBridge19
theorem q11EdgeS000G025082F00LogP5_exact : (q11EdgeS000G025082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F00LogP5 := by
  have hBridge1 : q11EdgeS000G025082F00LogP5 = N3.frac (707729448222983251556666270664512063256269800321118564208708920026632915379162754638360688711005819599410649) (3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201) := rfl
  have hBridge2 : q11EdgeS000G025082F00LogP4 = N3.frac (190499488268113344610164323969025500731102891053823661527598627031422481176426725539681) (680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161) := rfl
  have hBridge3 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt4 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge8 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge10 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge9.trans hBridge8
  have hInt11 : (680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190499488268113344610164323969025500731102891053823661527598627031422481176426725539681 : Int) * (3715125193548596887929 : Int) * (3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201 : Int) = (707729448222983251556666270664512063256269800321118564208708920026632915379162754638360688711005819599410649 : Int) * 680501687456753890046376803384993637087546364709724260117754215077814793370594229936961537699512161 * 5107487372973967836299641 := rfl
  have hBridge15 : (q11EdgeS000G025082F00LogP4 * (q11EdgeS000G025082F00LogY ^ 2)) = N3.frac (707729448222983251556666270664512063256269800321118564208708920026632915379162754638360688711005819599410649) (3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (707729448222983251556666270664512063256269800321118564208708920026632915379162754638360688711005819599410649 : Int) * 3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201 = (707729448222983251556666270664512063256269800321118564208708920026632915379162754638360688711005819599410649 : Int) * 3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201 := rfl
  have hBridge19 : (q11EdgeS000G025082F00LogP4 * (q11EdgeS000G025082F00LogY ^ 2)) = q11EdgeS000G025082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 4 q11EdgeS000G025082F00LogP4 q11EdgeS000G025082F00LogP5 q11EdgeS000G025082F00LogP4_exact hBridge19
theorem q11EdgeS000G025082F00LogP6_exact : (q11EdgeS000G025082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F00LogP6 := by
  have hBridge1 : q11EdgeS000G025082F00LogP6 = N3.frac (2629303503309452332266064280295362078136371255101735470285114507975892652853798058177736489099280100432454585136024932483902155921) (17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841) := rfl
  have hBridge2 : q11EdgeS000G025082F00LogP5 = N3.frac (707729448222983251556666270664512063256269800321118564208708920026632915379162754638360688711005819599410649) (3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201) := rfl
  have hBridge3 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hInt4 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge8 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge10 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge9.trans hBridge8
  have hInt11 : (3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (707729448222983251556666270664512063256269800321118564208708920026632915379162754638360688711005819599410649 : Int) * (3715125193548596887929 : Int) * (17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841 : Int) = (2629303503309452332266064280295362078136371255101735470285114507975892652853798058177736489099280100432454585136024932483902155921 : Int) * 3475653775972848045654255153646862602925860035550432857950019272561287719560261182207171720516107363808898261822673119434201 * 5107487372973967836299641 := rfl
  have hBridge15 : (q11EdgeS000G025082F00LogP5 * (q11EdgeS000G025082F00LogY ^ 2)) = N3.frac (2629303503309452332266064280295362078136371255101735470285114507975892652853798058177736489099280100432454585136024932483902155921) (17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2629303503309452332266064280295362078136371255101735470285114507975892652853798058177736489099280100432454585136024932483902155921 : Int) * 17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841 = (2629303503309452332266064280295362078136371255101735470285114507975892652853798058177736489099280100432454585136024932483902155921 : Int) * 17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841 := rfl
  have hBridge19 : (q11EdgeS000G025082F00LogP5 * (q11EdgeS000G025082F00LogY ^ 2)) = q11EdgeS000G025082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00LogY ^ 2) 5 q11EdgeS000G025082F00LogP5 q11EdgeS000G025082F00LogP6 q11EdgeS000G025082F00LogP5_exact hBridge19
def q11EdgeS000G025082F00LogPositive : QI := ⟨((2345692488597 : Rat) / 1099511627776), ((2345692488599 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082F00LogPositive_exact : logPos q11EdgeS000G025082F00LogArgument q11EdgeS000G025082F00LogK = q11EdgeS000G025082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082F00LogArgument q11EdgeS000G025082F00LogK q11EdgeS000G025082F00LogDown q11EdgeS000G025082F00LogUp q11EdgeS000G025082F00LogY q11EdgeS000G025082F00LogH0 q11EdgeS000G025082F00LogP6 q11EdgeS000G025082F00LogPositive
    q11EdgeS000G025082F00LogDown_exact q11EdgeS000G025082F00LogUp_exact q11EdgeS000G025082F00LogY_exact q11EdgeS000G025082F00LogH0_exact q11EdgeS000G025082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F00LogDown = N3.frac (1160463454603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082F00LogUp = N3.frac (290115863651) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G025082F00LogY = N3.frac (60951826827) (2259975082379) := rfl
  have hBridge7 : q11EdgeS000G025082F00LogH0 = N3.frac (191207327315081752911816481475113045685612100355605381796506450105790819850028073764375019101931931402665205392862203882419316) (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055) := rfl
  have hBridge8 : q11EdgeS000G025082F00LogP6 = N3.frac (2629303503309452332266064280295362078136371255101735470285114507975892652853798058177736489099280100432454585136024932483902155921) (17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160463454603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160463454602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259975082379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259975082378 rfl
  have hInt15 : (0 : Int) * 2259975082379 ≤ (60951826827 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60951826827 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G025082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60951826827 : Int) * (191207327315081752911816481475113045685612100355605381796506450105790819850028073764375019101931931402665205392862203882419316 : Int) * (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 : Int) = (11654435902562369868828641180875543870877968226370604350009879300436677881385265263174568166185772143996892805364123552914789218631790332 : Int) * 2259975082379 * 191160957678506642510984033450577443160922301955273807187251059990870824575814365021394444628385905009489404400247021568881055 := rfl
  have hBridge21 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0) = N3.frac (11654435902562369868828641180875543870877968226370604350009879300436677881385265263174568166185772143996892805364123552914789218631790332) (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (11654435902562369868828641180875543870877968226370604350009879300436677881385265263174568166185772143996892805364123552914789218631790332 : Int) * (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 : Int) = (23308871805124739737657282361751087741755936452741208700019758600873355762770530526349136332371544287993785610728247105829578437263580664 : Int) * 1 * 432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) = N3.frac (23308871805124739737657282361751087741755936452741208700019758600873355762770530526349136332371544287993785610728247105829578437263580664) (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40118756234295937541814585441165344849258858976857725010587523700682653444290181228031401428133866712217704370900341325713611512088813748659795587863946526839739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60951826827 : Int) * (2629303503309452332266064280295362078136371255101735470285114507975892652853798058177736489099280100432454585136024932483902155921 : Int) * (40118756234295937541814585441165344849258858976857725010587523700682653444290181228031401428133866712217704370900341325713611512088813748659795587863946526839739 : Int) = (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667 : Int) * 2259975082379 * 17751857773610613395964939654186254749300049329868233615580839028196646042756524683587939919177408648459366727271836945004681830351277888539419421841 := rfl
  have hBridge31 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) = N3.frac (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667) (40118756234295937541814585441165344849258858976857725010587523700682653444290181228031401428133866712217704370900341325713611512088813748659795587863946526839739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259975082379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60951826827 : Int) * (60951826827 : Int) * (5107487372973967836299641 : Int) = (3715125193548596887929 : Int) * 2259975082379 * 2259975082379 := rfl
  have hBridge36 : (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) = N3.frac (3715125193548596887929) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G025082F00LogY ^ 2) = (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogY) := pow_two q11EdgeS000G025082F00LogY
  have hBridge38 : (q11EdgeS000G025082F00LogY ^ 2) = N3.frac (3715125193548596887929) (5107487372973967836299641) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5107487372973967836299641 - (3715125193548596887929 : Int) * 1) * (5107487372973967836299641 : Int) = (5103772247780419239411712 : Int) * 1 * 5107487372973967836299641 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2)) = N3.frac (5103772247780419239411712) (5107487372973967836299641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40118756234295937541814585441165344849258858976857725010587523700682653444290181228031401428133866712217704370900341325713611512088813748659795587863946526839739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5107487372973967836299641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40089574331114240269887217184047370741619556611134280875454408803756801213520655465067451444381149766940550777100027093704549292490460894577244940539194610024448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5103772247780419239411712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667 : Int) * 5107487372973967836299641 * (40089574331114240269887217184047370741619556611134280875454408803756801213520655465067451444381149766940550777100027093704549292490460894577244940539194610024448 : Int) = (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667 : Int) * 40118756234295937541814585441165344849258858976857725010587523700682653444290181228031401428133866712217704370900341325713611512088813748659795587863946526839739 * (5103772247780419239411712 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))) = N3.frac (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667) (40089574331114240269887217184047370741619556611134280875454408803756801213520655465067451444381149766940550777100027093704549292490460894577244940539194610024448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40089574331114240269887217184047370741619556611134280875454408803756801213520655465067451444381149766940550777100027093704549292490460894577244940539194610024448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667 : Int) * (20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224 : Int) = (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667 : Int) * 1 * 40089574331114240269887217184047370741619556611134280875454408803756801213520655465067451444381149766940550777100027093704549292490460894577244940539194610024448 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2)))) = N3.frac (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667) (20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G025082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G025082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G025082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G025082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((290115863651 : Int) * 1099511627776 - (1160463454603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G025082F00LogUp - q11EdgeS000G025082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160463454603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160463454603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160463454603 : Int) = (1 : Int) * 1099511627776 * (1160463454603 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G025082F00LogUp - q11EdgeS000G025082F00LogDown) / q11EdgeS000G025082F00LogDown) = N3.frac (1) (1160463454603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((23308871805124739737657282361751087741755936452741208700019758600873355762770530526349136332371544287993785610728247105829578437263580664 : Int) * 20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224 - (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667 : Int) * 432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845) * (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) = (59481586523033565517112576365543625567268973779202702782574431082895996320313793002013063069477601296717178180460510477265692639051135282636971720378348051071699 : Int) * 432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 * 20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) = N3.frac (59481586523033565517112576365543625567268973779202702782574431082895996320313793002013063069477601296717178180460510477265692639051135282636971720378348051071699) (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G025082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((59481586523033565517112576365543625567268973779202702782574431082895996320313793002013063069477601296717178180460510477265692639051135282636971720378348051071699 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320) * (105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 : Int) = (224303203436231548629683137162357253887589697377430563148620047813238490847443805535327378700046718009897957997160818266687719744291357383798216991862889854666795042617564228707 : Int) * 1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) + ((q11EdgeS000G025082F00LogK : Rat) * L2.lo)) = N3.frac (224303203436231548629683137162357253887589697377430563148620047813238490847443805535327378700046718009897957997160818266687719744291357383798216991862889854666795042617564228707) (105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((23308871805124739737657282361751087741755936452741208700019758600873355762770530526349136332371544287993785610728247105829578437263580664 : Int) * 20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224 + (160260851809342159948492414501413297797830943631141620651981703806011919267486326591278265670418293891926139683753119923913171172908744692667 : Int) * 432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845) * (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) = (59481586523033565534741270064571263161603139374358165540335834882321574592031780420674374188901097221757787404206522805377568004263978474267420549398309967265069 : Int) * 432019001077131582006459844409822448732724569514988235171508676581423362758673727320237486096489389715623285486175907658081352096477429845 * 20044787165557120134943608592023685370809778305567140437727204401878400606760327732533725722190574883470275388550013546852274646245230447288622470269597305012224 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) = N3.frac (59481586523033565534741270064571263161603139374358165540335834882321574592031780420674374188901097221757787404206522805377568004263978474267420549398309967265069) (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160463454603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((59481586523033565534741270064571263161603139374358165540335834882321574592031780420674374188901097221757787404206522805377568004263978474267420549398309967265069 : Int) * 1160463454603 + (1 : Int) * 1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320) * (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) = (59481586523983585364950226950692984552951586523656694139909622044887404591083277085853944364478616183287477838377198390104196859813201057236678327567351554014509 : Int) * 1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 * 1160463454603 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) + ((q11EdgeS000G025082F00LogUp - q11EdgeS000G025082F00LogDown) / q11EdgeS000G025082F00LogDown)) = N3.frac (59481586523983585364950226950692984552951586523656694139909622044887404591083277085853944364478616183287477838377198390104196859813201057236678327567351554014509) (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G025082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((59481586523983585364950226950692984552951586523656694139909622044887404591083277085853944364478616183287477838377198390104196859813201057236678327567351554014509 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320) * (105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 : Int) = (224303203436322149582894448547270344002941212972116871002654357618384706900738413919474147021571954994383428235090938045188381561829887543732292530862396473809845494620517143453 : Int) * 1102463294105641607421898472561302695394537806806192724074996242103312033371818025289354914720481618590865146370250745076875105543487674600874235864827851775672320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) + ((q11EdgeS000G025082F00LogUp - q11EdgeS000G025082F00LogDown) / q11EdgeS000G025082F00LogDown)) + ((q11EdgeS000G025082F00LogK : Rat) * L2.hi)) = N3.frac (224303203436322149582894448547270344002941212972116871002654357618384706900738413919474147021571954994383428235090938045188381561829887543732292530862396473809845494620517143453) (105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345692488597 : Int) * 105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 ≤ (224303203436231548629683137162357253887589697377430563148620047813238490847443805535327378700046718009897957997160818266687719744291357383798216991862889854666795042617564228707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80955026328384705280159895456082828386393320556278177102885487908100219847866258559211994634149501419428850579716545961216037899709276496180243745011430701405336953863517765632 rfl
  have hInt114 : (224303203436231548629683137162357253887589697377430563148620047813238490847443805535327378700046718009897957997160818266687719744291357383798216991862889854666795042617564228707 : Int) * 1099511627776 < ((2345692488597 : Int)+1) * 105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24184066508533325212803749769566308671343820748328520368255968896491152963624565690947737680959905871112335406826226816043321988700116299465874024690322130594663046136482234367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) + ((q11EdgeS000G025082F00LogK : Rat) * L2.lo))) = N3.frac (2345692488597) 1099511627776 := root129_rdn_cert (2345692488597 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345692488599 : Int)-1) * 105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 < (224303203436322149582894448547270344002941212972116871002654357618384706900738413919474147021571954994383428235090938045188381561829887543732292530862396473809845494620517143453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75432735034892870108588851250754209270847183940388862040737425548446079174045784399216918194817133256235679191089016879036679758884896435626219250171562549264655804921731350527 rfl
  have hInt118 : (224303203436322149582894448547270344002941212972116871002654357618384706900738413919474147021571954994383428235090938045188381561829887543732292530862396473809845494620517143453 : Int) * 1099511627776 ≤ (2345692488599 : Int) * 105139092836918030492963645225649137057737141304606697471141456804591372811490824250159732315109407290541185986542772777259359888409392795646117769701752832000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29706357802025160384374793974894927786889957364217835430404031256145293637445039850942814120292274034305506795453755898222680129524496360019898519530190282735344195078268649472 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) + ((q11EdgeS000G025082F00LogUp - q11EdgeS000G025082F00LogDown) / q11EdgeS000G025082F00LogDown)) + ((q11EdgeS000G025082F00LogK : Rat) * L2.hi))) = N3.frac (2345692488599) 1099511627776 := root129_rup_cert (2345692488599 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G025082F00LogPositive.lo = N3.frac (2345692488597) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G025082F00LogPositive.hi = N3.frac (2345692488599) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345692488597 : Int) * 1099511627776 = (2345692488597 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) + ((q11EdgeS000G025082F00LogK : Rat) * L2.lo))) = q11EdgeS000G025082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345692488599 : Int) * 1099511627776 = (2345692488599 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082F00LogY * q11EdgeS000G025082F00LogP6) / ((1 : Rat) - (q11EdgeS000G025082F00LogY ^ 2))))) + ((q11EdgeS000G025082F00LogUp - q11EdgeS000G025082F00LogDown) / q11EdgeS000G025082F00LogDown)) + ((q11EdgeS000G025082F00LogK : Rat) * L2.hi))) = q11EdgeS000G025082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G025082F00LogValue : QI := ⟨((2345692488597 : Rat) / 1099511627776), ((2345692488599 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082F00LogValue_exact : logI q11EdgeS000G025082F00LogArgument = q11EdgeS000G025082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082F00LogArgument q11EdgeS000G025082F00LogK q11EdgeS000G025082F00LogPositive q11EdgeS000G025082F00LogValue q11EdgeS000G025082F00LogK_exact q11EdgeS000G025082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F00LogArgument = N3.frac (211248637112235870864606706439031517324941001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (211248637112235870864606706439031517324941001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211248637112235870864606706439031517324941000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F00LogPositive.lo = N3.frac (2345692488597) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082F00LogPositive.hi = N3.frac (2345692488599) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082F00LogValue.lo = N3.frac (2345692488597) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082F00LogValue.hi = N3.frac (2345692488599) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345692488597 : Int) * 1099511627776 = (2345692488597 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082F00LogPositive.lo = q11EdgeS000G025082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345692488599 : Int) * 1099511627776 = (2345692488599 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082F00LogPositive.hi = q11EdgeS000G025082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082F00AtanMagnitude : Rat := ((14532669207454620310749 : Rat) / 223970576050000000000)
def q11EdgeS000G025082F00AtanReduced : Rat := ((223970576050000000000 : Rat) / 14532669207454620310749)
def q11EdgeS000G025082F00AtanRatio : Rat := ((223970576050000000000 : Rat) / 14532669207454620310749)
def q11EdgeS000G025082F00AtanDown : Rat := ((1059071845 : Rat) / 68719476736)
def q11EdgeS000G025082F00AtanUp : Rat := ((16945149521 : Rat) / 1099511627776)
def q11EdgeS000G025082F00AtanIndex : Nat := 0
theorem q11EdgeS000G025082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082F00AtanArgument = q11EdgeS000G025082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082F00AtanArgument = N3.frac (14532669207454620310749) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (14532669207454620310749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532669207454620310749 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082F00AtanMagnitude = N3.frac (14532669207454620310749) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532669207454620310749 : Int) * 223970576050000000000 = (14532669207454620310749 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082F00AtanArgument = q11EdgeS000G025082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082F00AtanMagnitude = q11EdgeS000G025082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G025082F00AtanMagnitude = N3.frac (14532669207454620310749) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (14532669207454620310749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14308698631404620310748 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (14532669207454620310749 : Int) = (223970576050000000000 : Int) * 1 * (14532669207454620310749 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082F00AtanMagnitude) = N3.frac (223970576050000000000) (14532669207454620310749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082F00AtanReduced = N3.frac (223970576050000000000) (14532669207454620310749) := rfl
  have hInt14 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 14532669207454620310749 = (223970576050000000000 : Int) * 14532669207454620310749 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082F00AtanMagnitude) = q11EdgeS000G025082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082F00AtanIndex_exact : atIdx q11EdgeS000G025082F00AtanReduced = q11EdgeS000G025082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G025082F00AtanReduced = N3.frac (223970576050000000000) (14532669207454620310749) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14532669207454620310749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14532669207454620310748 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 14532669207454620310749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12740904599054620310748 rfl
  have hBridge13 : q11EdgeS000G025082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082F00AtanIndex]
theorem q11EdgeS000G025082F00AtanRatio_exact : (q11EdgeS000G025082F00AtanReduced - (q11EdgeS000G025082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082F00AtanReduced * ((q11EdgeS000G025082F00AtanIndex : Rat) / 4)) = q11EdgeS000G025082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G025082F00AtanReduced = N3.frac (223970576050000000000) (14532669207454620310749) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 14532669207454620310749) * (14532669207454620310749 : Int) = (223970576050000000000 : Int) * 14532669207454620310749 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082F00AtanReduced - ((q11EdgeS000G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (14532669207454620310749) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14532669207454620310749 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082F00AtanReduced * ((q11EdgeS000G025082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082F00AtanReduced * ((q11EdgeS000G025082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (14532669207454620310749 : Int) = (223970576050000000000 : Int) * 14532669207454620310749 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F00AtanReduced - ((q11EdgeS000G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F00AtanReduced * ((q11EdgeS000G025082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (14532669207454620310749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082F00AtanRatio = N3.frac (223970576050000000000) (14532669207454620310749) := rfl
  have hInt35 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14532669207454620310749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 14532669207454620310749 = (223970576050000000000 : Int) * 14532669207454620310749 := rfl
  have hBridge38 : ((q11EdgeS000G025082F00AtanReduced - ((q11EdgeS000G025082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082F00AtanReduced * ((q11EdgeS000G025082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082F00AtanDown_exact : rdn q11EdgeS000G025082F00AtanRatio = q11EdgeS000G025082F00AtanDown := by
  have hBridge1 : q11EdgeS000G025082F00AtanRatio = N3.frac (223970576050000000000) (14532669207454620310749) := rfl
  have hInt2 : 0 < (14532669207454620310749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16945149520 : Int) * 14532669207454620310749 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1645460584329331809520 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((16945149520 : Int)+1) * 14532669207454620310749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12887208623125288501228 rfl
  have hBridge5 : (rdn q11EdgeS000G025082F00AtanRatio) = N3.frac (16945149520) 1099511627776 := root129_rdn_cert (16945149520 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16945149520 : Int) * 68719476736 = (1059071845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082F00AtanRatio) = q11EdgeS000G025082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082F00AtanUp_exact : rup q11EdgeS000G025082F00AtanRatio = q11EdgeS000G025082F00AtanUp := by
  have hBridge1 : q11EdgeS000G025082F00AtanRatio = N3.frac (223970576050000000000) (14532669207454620310749) := rfl
  have hInt2 : 0 < (14532669207454620310749 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16945149521 : Int)-1) * 14532669207454620310749 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1645460584329331809519 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (16945149521 : Int) * 14532669207454620310749 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12887208623125288501229 rfl
  have hBridge5 : (rup q11EdgeS000G025082F00AtanRatio) = N3.frac (16945149521) 1099511627776 := root129_rup_cert (16945149521 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082F00AtanUp = N3.frac (16945149521) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16945149521 : Int) * 1099511627776 = (16945149521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082F00AtanRatio) = q11EdgeS000G025082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082F00AtanH0 : Rat := ((1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593 : Rat) / (693 * 2 ^ 360))
def q11EdgeS000G025082F00AtanH1 : Rat := ((114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671 : Rat) / (693 * 2 ^ 288))
def q11EdgeS000G025082F00AtanH2 : Rat := ((72969038851641012794990190593566084575936016012715562149830229782573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G025082F00AtanH3 : Rat := ((2207366003168946490279073908237721158066567759 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G025082F00AtanH4 : Rat := ((51935936613010252014431 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G025082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082F00AtanP1 : Rat := ((1121633172871704025 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G025082F00AtanP2 : Rat := ((1258060974486245885971702507201200625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G025082F00AtanP3 : Rat := ((1411082922479075858609473831333659610857010569645015625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G025082F00AtanP4 : Rat := ((1582717415525282622054541046919974861599556604432455602485415441500390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G025082F00AtanP5 : Rat := ((1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G025082F00AtanP6 : Rat := ((1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G025082F00AtanH6_exact : hsum (-q11EdgeS000G025082F00AtanDown ^ 2) 6 0 = q11EdgeS000G025082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge8 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (-1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082F00AtanH5_exact : hsum (-q11EdgeS000G025082F00AtanDown ^ 2) 5 1 = q11EdgeS000G025082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge8 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (-1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1121633172871704025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH6)) = q11EdgeS000G025082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F00AtanDown ^ 2) 5 0 q11EdgeS000G025082F00AtanH6 q11EdgeS000G025082F00AtanH5 q11EdgeS000G025082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c440de786d1c4212 : q11EdgeS000G025082F00AtanH4 = N3.frac (51935936613010252014431) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanH4_exact : hsum (-q11EdgeS000G025082F00AtanDown ^ 2) 4 2 = q11EdgeS000G025082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge8 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (-1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F00AtanH4 = N3.frac (51935936613010252014431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c440de786d1c4212
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1121633172871704025 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-1121633172871704025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH5) = N3.frac (-1121633172871704025) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-1121633172871704025 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51935936613010252014431 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH5)) = N3.frac (51935936613010252014431) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51935936613010252014431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51935936613010252014431 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH5)) = q11EdgeS000G025082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F00AtanDown ^ 2) 4 1 q11EdgeS000G025082F00AtanH5 q11EdgeS000G025082F00AtanH4 q11EdgeS000G025082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6cd6dfccac972ddd : q11EdgeS000G025082F00AtanH3 = N3.frac (2207366003168946490279073908237721158066567759) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanH3_exact : hsum (-q11EdgeS000G025082F00AtanDown ^ 2) 3 3 = q11EdgeS000G025082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge8 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (-1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F00AtanH3 = N3.frac (2207366003168946490279073908237721158066567759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6cd6dfccac972ddd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F00AtanH4 = N3.frac (51935936613010252014431) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_c440de786d1c4212
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1121633172871704025 : Int) * (51935936613010252014431 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-58253069369314390423171536352375860784775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH4) = N3.frac (-58253069369314390423171536352375860784775) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-58253069369314390423171536352375860784775 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207366003168946490279073908237721158066567759 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH4)) = N3.frac (2207366003168946490279073908237721158066567759) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207366003168946490279073908237721158066567759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207366003168946490279073908237721158066567759 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH4)) = q11EdgeS000G025082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F00AtanDown ^ 2) 3 2 q11EdgeS000G025082F00AtanH4 q11EdgeS000G025082F00AtanH3 q11EdgeS000G025082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d15d9d15579f0aea : q11EdgeS000G025082F00AtanH2 = N3.frac (72969038851641012794990190593566084575936016012715562149830229782573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanH2_exact : hsum (-q11EdgeS000G025082F00AtanDown ^ 2) 2 4 = q11EdgeS000G025082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge8 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (-1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F00AtanH2 = N3.frac (72969038851641012794990190593566084575936016012715562149830229782573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d15d9d15579f0aea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F00AtanH3 = N3.frac (2207366003168946490279073908237721158066567759) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6cd6dfccac972ddd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1121633172871704025 : Int) * (2207366003168946490279073908237721158066567759 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-2475854933823517333400518243505004211657019972994389881455529975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH3) = N3.frac (-2475854933823517333400518243505004211657019972994389881455529975) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-2475854933823517333400518243505004211657019972994389881455529975 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72969038851641012794990190593566084575936016012715562149830229782573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH3)) = N3.frac (72969038851641012794990190593566084575936016012715562149830229782573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72969038851641012794990190593566084575936016012715562149830229782573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72969038851641012794990190593566084575936016012715562149830229782573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH3)) = q11EdgeS000G025082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F00AtanDown ^ 2) 2 3 q11EdgeS000G025082F00AtanH3 q11EdgeS000G025082F00AtanH2 q11EdgeS000G025082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5821a49cc7abc92 : q11EdgeS000G025082F00AtanH1 = N3.frac (114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanH1_exact : hsum (-q11EdgeS000G025082F00AtanDown ^ 2) 1 5 = q11EdgeS000G025082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge8 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (-1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F00AtanH1 = N3.frac (114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e5821a49cc7abc92
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F00AtanH2 = N3.frac (72969038851641012794990190593566084575936016012715562149830229782573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_d15d9d15579f0aea
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1121633172871704025 : Int) * (72969038851641012794990190593566084575936016012715562149830229782573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-16368898913712950290778856378563107842091216707543758321725165319732177735939951791265 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH2) = N3.frac (-16368898913712950290778856378563107842091216707543758321725165319732177735939951791265) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-16368898913712950290778856378563107842091216707543758321725165319732177735939951791265 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH2)) = N3.frac (114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH2)) = q11EdgeS000G025082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F00AtanDown ^ 2) 1 4 q11EdgeS000G025082F00AtanH2 q11EdgeS000G025082F00AtanH1 q11EdgeS000G025082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73f859b74a5932ed : q11EdgeS000G025082F00AtanH0 = N3.frac (1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanH0_exact : hsum (-q11EdgeS000G025082F00AtanDown ^ 2) 0 6 = q11EdgeS000G025082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge8 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (-1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082F00AtanH0 = N3.frac (1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_73f859b74a5932ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082F00AtanH1 = N3.frac (114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_e5821a49cc7abc92
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1121633172871704025 : Int) * (114865298711747001387602520465537050955363279617479778970425453497000111632159269796344671 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-128836729446912846047722192396208941336543266834097057312214779280008951470118221726080422261560991998000775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH1) = N3.frac (-128836729446912846047722192396208941336543266834097057312214779280008951470118221726080422261560991998000775) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-128836729446912846047722192396208941336543266834097057312214779280008951470118221726080422261560991998000775 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH1)) = N3.frac (1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082F00AtanDown ^ 2)) * q11EdgeS000G025082F00AtanH1)) = q11EdgeS000G025082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082F00AtanDown ^ 2) 0 5 q11EdgeS000G025082F00AtanH1 q11EdgeS000G025082F00AtanH0 q11EdgeS000G025082F00AtanH1_exact hBridge33
theorem q11EdgeS000G025082F00AtanP0_exact : (q11EdgeS000G025082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_91d022434b01cbbf : q11EdgeS000G025082F00AtanP1 = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanP1_exact : (q11EdgeS000G025082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G025082F00AtanP1 = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_91d022434b01cbbf
  have hBridge2 : q11EdgeS000G025082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge10 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1121633172871704025 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F00AtanP0 * (q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1121633172871704025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (1121633172871704025 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F00AtanP0 * (q11EdgeS000G025082F00AtanDown ^ 2)) = q11EdgeS000G025082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00AtanDown ^ 2) 0 q11EdgeS000G025082F00AtanP0 q11EdgeS000G025082F00AtanP1 q11EdgeS000G025082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_77e998c137ff142c : q11EdgeS000G025082F00AtanP2 = N3.frac (1258060974486245885971702507201200625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanP2_exact : (q11EdgeS000G025082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G025082F00AtanP2 = N3.frac (1258060974486245885971702507201200625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_77e998c137ff142c
  have hBridge2 : q11EdgeS000G025082F00AtanP1 = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_91d022434b01cbbf
  have hBridge3 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge10 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1121633172871704025 : Int) * (1121633172871704025 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (1258060974486245885971702507201200625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F00AtanP1 * (q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (1258060974486245885971702507201200625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1258060974486245885971702507201200625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (1258060974486245885971702507201200625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F00AtanP1 * (q11EdgeS000G025082F00AtanDown ^ 2)) = q11EdgeS000G025082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00AtanDown ^ 2) 1 q11EdgeS000G025082F00AtanP1 q11EdgeS000G025082F00AtanP2 q11EdgeS000G025082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc4fe940a6541584 : q11EdgeS000G025082F00AtanP3 = N3.frac (1411082922479075858609473831333659610857010569645015625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanP3_exact : (q11EdgeS000G025082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G025082F00AtanP3 = N3.frac (1411082922479075858609473831333659610857010569645015625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fc4fe940a6541584
  have hBridge2 : q11EdgeS000G025082F00AtanP2 = N3.frac (1258060974486245885971702507201200625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_77e998c137ff142c
  have hBridge3 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge10 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1258060974486245885971702507201200625 : Int) * (1121633172871704025 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1411082922479075858609473831333659610857010569645015625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F00AtanP2 * (q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (1411082922479075858609473831333659610857010569645015625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1411082922479075858609473831333659610857010569645015625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1411082922479075858609473831333659610857010569645015625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F00AtanP2 * (q11EdgeS000G025082F00AtanDown ^ 2)) = q11EdgeS000G025082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00AtanDown ^ 2) 2 q11EdgeS000G025082F00AtanP2 q11EdgeS000G025082F00AtanP3 q11EdgeS000G025082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fa23aac89a6e20df : q11EdgeS000G025082F00AtanP4 = N3.frac (1582717415525282622054541046919974861599556604432455602485415441500390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanP4_exact : (q11EdgeS000G025082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G025082F00AtanP4 = N3.frac (1582717415525282622054541046919974861599556604432455602485415441500390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fa23aac89a6e20df
  have hBridge2 : q11EdgeS000G025082F00AtanP3 = N3.frac (1411082922479075858609473831333659610857010569645015625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_fc4fe940a6541584
  have hBridge3 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge10 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1411082922479075858609473831333659610857010569645015625 : Int) * (1121633172871704025 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (1582717415525282622054541046919974861599556604432455602485415441500390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F00AtanP3 * (q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (1582717415525282622054541046919974861599556604432455602485415441500390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1582717415525282622054541046919974861599556604432455602485415441500390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (1582717415525282622054541046919974861599556604432455602485415441500390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F00AtanP3 * (q11EdgeS000G025082F00AtanDown ^ 2)) = q11EdgeS000G025082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00AtanDown ^ 2) 3 q11EdgeS000G025082F00AtanP3 q11EdgeS000G025082F00AtanP4 q11EdgeS000G025082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a5bff4fa653eae75 : q11EdgeS000G025082F00AtanP5 = N3.frac (1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanP5_exact : (q11EdgeS000G025082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G025082F00AtanP5 = N3.frac (1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a5bff4fa653eae75
  have hBridge2 : q11EdgeS000G025082F00AtanP4 = N3.frac (1582717415525282622054541046919974861599556604432455602485415441500390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fa23aac89a6e20df
  have hBridge3 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge10 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1582717415525282622054541046919974861599556604432455602485415441500390625 : Int) * (1121633172871704025 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F00AtanP4 * (q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F00AtanP4 * (q11EdgeS000G025082F00AtanDown ^ 2)) = q11EdgeS000G025082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00AtanDown ^ 2) 4 q11EdgeS000G025082F00AtanP4 q11EdgeS000G025082F00AtanP5 q11EdgeS000G025082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d04e149cfef980ae : q11EdgeS000G025082F00AtanP6 = N3.frac (1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanP6_exact : (q11EdgeS000G025082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G025082F00AtanP6 = N3.frac (1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d04e149cfef980ae
  have hBridge2 : q11EdgeS000G025082F00AtanP5 = N3.frac (1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a5bff4fa653eae75
  have hBridge3 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1059071845 : Int) * (1059071845 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (1121633172871704025 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082F00AtanDown ^ 2) = (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanDown) := pow_two q11EdgeS000G025082F00AtanDown
  have hBridge10 : (q11EdgeS000G025082F00AtanDown ^ 2) = N3.frac (1121633172871704025) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1775228356534925935122498382368549434304027607778275867463991994708200220110855046884765625 : Int) * (1121633172871704025 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082F00AtanP5 * (q11EdgeS000G025082F00AtanDown ^ 2)) = N3.frac (1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082F00AtanP5 * (q11EdgeS000G025082F00AtanDown ^ 2)) = q11EdgeS000G025082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082F00AtanDown ^ 2) 5 q11EdgeS000G025082F00AtanP5 q11EdgeS000G025082F00AtanP6 q11EdgeS000G025082F00AtanP5_exact hBridge19
def q11EdgeS000G025082F00AtanSeries : QI := ⟨((8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Rat) / (693 * 2 ^ 468)), ((8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Rat) / (693 * 2 ^ 468))⟩
def q11EdgeS000G025082F00AtanShifted : QI := ⟨((8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Rat) / (693 * 2 ^ 468)), ((8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Rat) / (693 * 2 ^ 468))⟩
def q11EdgeS000G025082F00AtanPositive : QI := ⟨((78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059 : Rat) / (66089630126953125 * 2 ^ 468)), ((78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613 : Rat) / (66089630126953125 * 2 ^ 468))⟩
def q11EdgeS000G025082F00AtanValue : QI := ⟨((855082509021 : Rat) / 549755813888), ((427541254511 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_a05533c310c5242e : q11EdgeS000G025082F00AtanSeries.lo = N3.frac (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56ba35c2a301d305 : q11EdgeS000G025082F00AtanSeries.hi = N3.frac (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanSeries_exact : atser q11EdgeS000G025082F00AtanRatio = q11EdgeS000G025082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082F00AtanRatio q11EdgeS000G025082F00AtanDown q11EdgeS000G025082F00AtanUp q11EdgeS000G025082F00AtanH0 q11EdgeS000G025082F00AtanP6 q11EdgeS000G025082F00AtanSeries
    q11EdgeS000G025082F00AtanDown_exact q11EdgeS000G025082F00AtanUp_exact q11EdgeS000G025082F00AtanH0_exact q11EdgeS000G025082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F00AtanDown = N3.frac (1059071845) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G025082F00AtanUp = N3.frac (16945149521) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082F00AtanH0 = N3.frac (1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_73f859b74a5932ed
  have hBridge7 : q11EdgeS000G025082F00AtanP6 = N3.frac (1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_d04e149cfef980ae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (1059071845 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1059071845 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (1059071845 : Int) * (1627411173132819514081362331382614351030011463126631573342840428492540845452953533098617325458383150209132937593 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (1723545353703389592830151884410886781668831890624671169015454830144185801931719358998021217822175313608898556066888369085 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanH0) = N3.frac (1723545353703389592830151884410886781668831890624671169015454830144185801931719358998021217822175313608898556066888369085) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1059071845 : Int) * (1991155014112089609082144059904075683003885673382213373326133318035894191648953370246086677006326406494140625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2108776214476691779095955066078399956618560342277968107472181799848246237774440638145491121047009183997969493408203125 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanP6) = N3.frac (2108776214476691779095955066078399956618560342277968107472181799848246237774440638145491121047009183997969493408203125) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2108776214476691779095955066078399956618560342277968107472181799848246237774440638145491121047009183997969493408203125 : Int) * 1 * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (162213554959745521468919620467569227432196949405997546728629369219095864444187741395807009311308398769074576416015625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanP6) / (13 : Rat)) = N3.frac (162213554959745521468919620467569227432196949405997546728629369219095864444187741395807009311308398769074576416015625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((1723545353703389592830151884410886781668831890624671169015454830144185801931719358998021217822175313608898556066888369085 : Int) * ((1 * 2 ^ 468 : Nat) : Int) - (162213554959745521468919620467569227432196949405997546728629369219095864444187741395807009311308398769074576416015625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanH0) - ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanP6) / (13 : Rat))) = N3.frac (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((1723545353703389592830151884410886781668831890624671169015454830144185801931719358998021217822175313608898556066888369085 : Int) * ((1 * 2 ^ 468 : Nat) : Int) + (162213554959745521468919620467569227432196949405997546728629369219095864444187741395807009311308398769074576416015625 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (8139212810034594550404981339361017022246764431988874201329943200052019964209901137928488548358855861833396106696910522680970950654158043816285 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanH0) + ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanP6) / (13 : Rat))) = N3.frac (8139212810034594550404981339361017022246764431988874201329943200052019964209901137928488548358855861833396106696910522680970950654158043816285) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16945149521 : Int) * 68719476736 - (1059071845 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G025082F00AtanUp - q11EdgeS000G025082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((8139212810034594550404981339361017022246764431988874201329943200052019964209901137928488548358855861833396106696910522680970950654158043816285 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 468 : Nat) : Int)) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Int) * ((693 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanH0) + ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F00AtanUp - q11EdgeS000G025082F00AtanDown)) = N3.frac (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082F00AtanSeries.lo = N3.frac (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a05533c310c5242e
  have hBridge52 : q11EdgeS000G025082F00AtanSeries.hi = N3.frac (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_56ba35c2a301d305
  have hInt53 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanH0) - ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanP6) / (13 : Rat))) = q11EdgeS000G025082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanH0) + ((q11EdgeS000G025082F00AtanDown * q11EdgeS000G025082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G025082F00AtanUp - q11EdgeS000G025082F00AtanDown)) = q11EdgeS000G025082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3cee221d2e13c4b6 : q11EdgeS000G025082F00AtanShifted.lo = N3.frac (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_66df18e7fd08502c : q11EdgeS000G025082F00AtanShifted.hi = N3.frac (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293) (((693 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanShifted_exact : atanS q11EdgeS000G025082F00AtanReduced = q11EdgeS000G025082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082F00AtanReduced q11EdgeS000G025082F00AtanRatio q11EdgeS000G025082F00AtanIndex q11EdgeS000G025082F00AtanSeries q11EdgeS000G025082F00AtanShifted
    q11EdgeS000G025082F00AtanIndex_exact q11EdgeS000G025082F00AtanRatio_exact q11EdgeS000G025082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F00AtanSeries.lo = N3.frac (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a05533c310c5242e
  have hBridge5 : q11EdgeS000G025082F00AtanSeries.hi = N3.frac (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_56ba35c2a301d305
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 468 : Nat) : Int) + (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Int) * 1) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Int) * 1 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082F00AtanSeries.lo) = N3.frac (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 468 : Nat) : Int) + (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Int) * 1) * (((693 * 2 ^ 468 : Nat) : Int) : Int) = (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Int) * 1 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082F00AtanSeries.hi) = N3.frac (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293) (((693 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082F00AtanShifted.lo = N3.frac (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3cee221d2e13c4b6
  have hBridge17 : q11EdgeS000G025082F00AtanShifted.hi = N3.frac (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66df18e7fd08502c
  have hInt18 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082F00AtanSeries.lo) = q11EdgeS000G025082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Int) * ((693 * 2 ^ 468 : Nat) : Int) = (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Int) * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082F00AtanSeries.hi) = q11EdgeS000G025082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cf5da0a64187224c : q11EdgeS000G025082F00AtanPositive.lo = N3.frac (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8528ff647543c5b1 : q11EdgeS000G025082F00AtanPositive.hi = N3.frac (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G025082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082F00AtanPositive_exact : atanP q11EdgeS000G025082F00AtanMagnitude = q11EdgeS000G025082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082F00AtanMagnitude q11EdgeS000G025082F00AtanReduced q11EdgeS000G025082F00AtanShifted q11EdgeS000G025082F00AtanPositive
    q11EdgeS000G025082F00AtanReduced_exact q11EdgeS000G025082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F00AtanMagnitude = N3.frac (14532669207454620310749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (14532669207454620310749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14308698631404620310748 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082F00AtanShifted.lo = N3.frac (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3cee221d2e13c4b6
  have hBridge24 : q11EdgeS000G025082F00AtanShifted.hi = N3.frac (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293) (((693 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66df18e7fd08502c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 468 : Nat) : Int) - (8139212810514959574911412513782977279649553683609236924638803421700305551551384279505813187550531427690938288602283549980034119473527816659293 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059 : Int) * 100000000000000000000 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F00AtanShifted.hi) = N3.frac (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 468 : Nat) : Int) - (8139212810034594550404756511373842814954008509394906150380722175080143251610135257622750881490736217623821518182005049240277013291245446160035 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) = (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613 : Int) * 200000000000000000000 * ((693 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F00AtanShifted.lo) = N3.frac (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082F00AtanPositive.lo = N3.frac (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cf5da0a64187224c
  have hBridge46 : q11EdgeS000G025082F00AtanPositive.hi = N3.frac (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8528ff647543c5b1
  have hInt47 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082F00AtanShifted.hi) = q11EdgeS000G025082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) = (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082F00AtanShifted.lo) = q11EdgeS000G025082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082F00AtanValue_exact : atanI q11EdgeS000G025082F00AtanArgument = q11EdgeS000G025082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082F00AtanArgument q11EdgeS000G025082F00AtanMagnitude q11EdgeS000G025082F00AtanPositive q11EdgeS000G025082F00AtanValue
    q11EdgeS000G025082F00AtanMagnitude_exact q11EdgeS000G025082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F00AtanArgument = N3.frac (14532669207454620310749) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (14532669207454620310749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532669207454620310749 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082F00AtanPositive.lo = N3.frac (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cf5da0a64187224c
  have hBridge10 : q11EdgeS000G025082F00AtanPositive.hi = N3.frac (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613) (((66089630126953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8528ff647543c5b1
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1710165018042 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) ≤ (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37758372833847149139578065258681902173283858065783124030662282127631751373788683004321345944187263657173890001327862109880615483358257411392909192776892022784 rfl
  have hInt13 : (78344675140585587830960486176293174705599078997932571801121013084960096141943881968915871448217112645250185610197301203983614370456356002950595183906437259059 : Int) * 1099511627776 < ((1710165018042 : Int)+1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12611550759838408375490074627956812057423488229848017546844988675586551292469793082183693870276551436186952745986384020913332409504738249407090807223107977215 rfl
  have hBridge14 : (rdn q11EdgeS000G025082F00AtanPositive.lo) = N3.frac (1710165018042) 1099511627776 := root129_rdn_cert (1710165018042 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1710165018044 : Int)-1) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) < (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37758373110782307469955758309775986273846146350119812225706942672543621091144575701980377916008784595978433982944058814499212560676074646048497252586055794687 rfl
  have hInt17 : (78344675140631399009849521463436667959549345804220617168830839608176777459795908166480076050734100217072473379690865711420991733509932617143693989838037393613 : Int) * 1099511627776 ≤ (1710165018044 : Int) * ((66089630126953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12611550482903250045112381576862727956861199945511329351800328130674681575113900384524661898455030497382408764370187316294735332186921014751502747413944205312 rfl
  have hBridge18 : (rup q11EdgeS000G025082F00AtanPositive.hi) = N3.frac (1710165018044) 1099511627776 := root129_rup_cert (1710165018044 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082F00AtanValue.lo = N3.frac (855082509021) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G025082F00AtanValue.hi = N3.frac (427541254511) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710165018042 : Int) * 549755813888 = (855082509021 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082F00AtanPositive.lo) = q11EdgeS000G025082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710165018044 : Int) * 274877906944 = (427541254511 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082F00AtanPositive.hi) = q11EdgeS000G025082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082F00 : EV := ⟨⟨((289644049075 : Rat) / 1099511627776), ((289644049079 : Rat) / 1099511627776)⟩, ⟨((2345692488597 : Rat) / 2199023255552), ((2345692488599 : Rat) / 2199023255552)⟩, ⟨((855082509021 : Rat) / 549755813888), ((427541254511 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G025082F00AtU_exact : edge q11EdgeS000G025082F00U q11EdgeS000G025082Y = q11EdgeS000G025082F00 := by
  refine q11Edge082_exact q11EdgeS000G025082F00U q11EdgeS000G025082Y q11EdgeS000G025082F00LogArgument q11EdgeS000G025082F00AtanArgument q11EdgeS000G025082F00LogValue q11EdgeS000G025082F00AtanValue q11EdgeS000G025082F00
    q11EdgeS000G025082F00LogArgument_exact q11EdgeS000G025082F00AtanArgument_exact q11EdgeS000G025082F00LogValue_exact q11EdgeS000G025082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082F00U = N3.frac (14532669207454620310749) (5001913114507205005000) := rfl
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
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (14532669207454620310749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532669207454620310749 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082F00LogValue.lo = N3.frac (2345692488597) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082F00LogValue.hi = N3.frac (2345692488599) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345692488597 : Int) * (2199023255552 : Int) = (2345692488597 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.lo) = N3.frac (2345692488597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345692488599 : Int) * (2199023255552 : Int) = (2345692488599 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.hi) = N3.frac (2345692488599) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082F00AtanValue.lo = N3.frac (855082509021) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G025082F00AtanValue.hi = N3.frac (427541254511) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345692488597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146669233045 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.lo) - (1 : Rat)) = N3.frac (146669233045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532669207454620310749 : Int) * (146669233045 : Int) * (2199864652210375542051073687552000 : Int) = (426299089350811431523847079900141 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.lo) - (1 : Rat))) = N3.frac (426299089350811431523847079900141) (2199864652210375542051073687552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (855082509021 : Int) * (4296610648848389730568503296 : Int) = (299239565805801080542265625 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082F00AtanValue.lo) = N3.frac (299239565805801080542265625) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2199864652210375542051073687552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((426299089350811431523847079900141 : Int) * 4296610648848389730568503296 + (299239565805801080542265625 : Int) * 2199864652210375542051073687552000) * (2199864652210375542051073687552000 : Int) = (579509747043381584761487079900141 : Int) * 2199864652210375542051073687552000 * 4296610648848389730568503296 := rfl
  have hBridge57 : ((q11EdgeS000G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F00AtanValue.lo)) = N3.frac (579509747043381584761487079900141) (2199864652210375542051073687552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345692488599 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146669233047 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.hi) - (1 : Rat)) = N3.frac (146669233047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532669207454620310749 : Int) * (146669233047 : Int) * (10999323261051877710255368437760000 : Int) = (2131495446783122496034144640122203 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.hi) - (1 : Rat))) = N3.frac (2131495446783122496034144640122203) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (427541254511 : Int) * (2148305324424194865284251648 : Int) = (149619782903075517283671875 : Int) * 1000382622901441001 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082F00AtanValue.hi) = N3.frac (149619782903075517283671875) (2148305324424194865284251648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2131495446783122496034144640122203 : Int) * 2148305324424194865284251648 + (149619782903075517283671875 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (2897548735246869144526544640122203 : Int) * 10999323261051877710255368437760000 * 2148305324424194865284251648 := rfl
  have hBridge77 : ((q11EdgeS000G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F00AtanValue.hi)) = N3.frac (2897548735246869144526544640122203) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2199864652210375542051073687552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (289644049075 : Int) * 2199864652210375542051073687552000 ≤ (579509747043381584761487079900141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 546668822584262621644297827516416 rfl
  have hInt80 : (579509747043381584761487079900141 : Int) * 1099511627776 < ((289644049075 : Int)+1) * 2199864652210375542051073687552000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1653195829626112920406775860035583 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F00AtanValue.lo))) = N3.frac (289644049075) 1099511627776 := root129_rdn_cert (289644049075 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((289644049079 : Int)-1) * 10999323261051877710255368437760000 < (2897548735246869144526544640122203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2678084892789498401961911703830527 rfl
  have hInt84 : (2897548735246869144526544640122203 : Int) * 1099511627776 ≤ (289644049079 : Int) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8321238368262379308293456733929472 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F00AtanValue.hi))) = N3.frac (289644049079) 1099511627776 := root129_rup_cert (289644049079 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082F00.g.lo = N3.frac (289644049075) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (289644049075 : Int) * 1099511627776 = (289644049075 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F00AtanValue.lo))) = q11EdgeS000G025082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082F00.g.hi = N3.frac (289644049079) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (289644049079 : Int) * 1099511627776 = (289644049079 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082F00AtanValue.hi))) = q11EdgeS000G025082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082F00.l.lo = N3.frac (2345692488597) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345692488597 : Int) * 2199023255552 = (2345692488597 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.lo) = q11EdgeS000G025082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082F00.l.hi = N3.frac (2345692488599) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345692488599 : Int) * 2199023255552 = (2345692488599 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082F00LogValue.hi) = q11EdgeS000G025082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082F00.a.lo = N3.frac (855082509021) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855082509021 : Int) * 549755813888 = (855082509021 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G025082F00AtanValue.lo = q11EdgeS000G025082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082F00.a.hi = N3.frac (427541254511) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (427541254511 : Int) * 274877906944 = (427541254511 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G025082F00AtanValue.hi = q11EdgeS000G025082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082F00_exact : edge (q11EdgeS000G025082X + frequencyEdge 0) q11EdgeS000G025082Y = q11EdgeS000G025082F00 := by
  rw [q11EdgeS000G025082F00U_exact]
  exact q11EdgeS000G025082F00AtU_exact

end Li2Lean.P0.Q11Data
end
