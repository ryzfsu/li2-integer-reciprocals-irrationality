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
def q11EdgeS000G025082P08U : Rat := ((5779321257067011551999 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082P08LogArgument : Rat := ((33450717011322791456471753633587314680896001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082P08AtanArgument : Rat := ((5779321257067011551999 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082P08U_exact : q11EdgeS000G025082X - pinnedEdge 8 = q11EdgeS000G025082P08U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 32 - (40 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (5779321257067011551999 : Int) * 5001913114507205005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G025082X - pinnedEdge 8) = N3.frac (5779321257067011551999) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082P08U = N3.frac (5779321257067011551999) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5779321257067011551999 : Int) * 5001913114507205005000 = (5779321257067011551999 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X - pinnedEdge 8) = q11EdgeS000G025082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082P08LogArgument_exact : q11EdgeS000G025082P08U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082P08LogArgument := by
  have hBridge1 : q11EdgeS000G025082P08U = N3.frac (5779321257067011551999) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5779321257067011551999 : Int) * (5779321257067011551999 : Int) * (25019134805079167728249128057097050025000000 : Int) = (33400554192386622622869253633587314680896001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082P08U * q11EdgeS000G025082P08U) = N3.frac (33400554192386622622869253633587314680896001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08U ^ 2) = (q11EdgeS000G025082P08U * q11EdgeS000G025082P08U) := pow_two q11EdgeS000G025082P08U
  have hBridge8 : (q11EdgeS000G025082P08U ^ 2) = N3.frac (33400554192386622622869253633587314680896001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33400554192386622622869253633587314680896001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (33450717011322791456471753633587314680896001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082P08U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (33450717011322791456471753633587314680896001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082P08LogArgument = N3.frac (33450717011322791456471753633587314680896001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33450717011322791456471753633587314680896001 : Int) * 25019134805079167728249128057097050025000000 = (33450717011322791456471753633587314680896001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082P08U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082P08AtanArgument_exact : q11EdgeS000G025082P08U / q11EdgeS000G025082Y = q11EdgeS000G025082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G025082P08U = N3.frac (5779321257067011551999) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5779321257067011551999 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (5779321257067011551999 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082P08U / q11EdgeS000G025082Y) = N3.frac (5779321257067011551999) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082P08AtanArgument = N3.frac (5779321257067011551999) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5779321257067011551999 : Int) * 223970576050000000000 = (5779321257067011551999 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082P08U / q11EdgeS000G025082Y) = q11EdgeS000G025082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082P08LogK : Int := 1
def q11EdgeS000G025082P08LogDown : Rat := ((45939153919 : Rat) / 68719476736)
def q11EdgeS000G025082P08LogUp : Rat := ((735026462705 : Rat) / 1099511627776)
def q11EdgeS000G025082P08LogY : Rat := ((-22780322817 : Rat) / 114658630655)
theorem q11EdgeS000G025082P08LogK_exact : logRed q11EdgeS000G025082P08LogArgument = q11EdgeS000G025082P08LogK := by
  have hBridge1 : q11EdgeS000G025082P08LogArgument = N3.frac (33450717011322791456471753633587314680896001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9210489538663376988105322599768486239895999 : Int) * 33450717011322791456471753633587314680896001 + (12314473761539921693524727411228677373345935 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082P08LogArgument.num = (33450717011322791456471753633587314680896001 : Int) ∧ q11EdgeS000G025082P08LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (-9210489538663376988105322599768486239895999) (12314473761539921693524727411228677373345935) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33450717011322791456471753633587314680896001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33450717011322791456471753633587314680896001 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33450717011322791456471753633587314680896001 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33450717011322791456471753633587314680896001 : Int) * 1 * (25019134805079167728249128057097050025000000 : Int) = (33450717011322791456471753633587314680896001 : Int) * 25019134805079167728249128057097050025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G025082P08LogArgument / pow2z (0 : Int)) = N3.frac (33450717011322791456471753633587314680896001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt41 : (4 : Int) * 25019134805079167728249128057097050025000000 < (33450717011322791456471753633587314680896001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 275611813651703456418748672373743942688002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G025082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G025082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33450717011322791456471753633587314680896001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G025082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G025082P08LogDown_exact : rdn (q11EdgeS000G025082P08LogArgument / pow2z q11EdgeS000G025082P08LogK) = q11EdgeS000G025082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogArgument = N3.frac (33450717011322791456471753633587314680896001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50038269610158335456498256114194100050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33450717011322791456471753633587314680896001 : Int) * 1 * (50038269610158335456498256114194100050000000 : Int) = (33450717011322791456471753633587314680896001 : Int) * 25019134805079167728249128057097050025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P08LogArgument / pow2z q11EdgeS000G025082P08LogK) = N3.frac (33450717011322791456471753633587314680896001) (50038269610158335456498256114194100050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50038269610158335456498256114194100050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735026462704 : Int) * 50038269610158335456498256114194100050000000 ≤ (33450717011322791456471753633587314680896001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10113881322907425270101385598534534478923776 rfl
  have hInt18 : (33450717011322791456471753633587314680896001 : Int) * 1099511627776 < ((735026462704 : Int)+1) * 50038269610158335456498256114194100050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39924388287250910186396870515659565571076223 rfl
  have hBridge19 : (rdn (q11EdgeS000G025082P08LogArgument / pow2z q11EdgeS000G025082P08LogK)) = N3.frac (735026462704) 1099511627776 := root129_rdn_cert (735026462704 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P08LogDown = N3.frac (45939153919) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735026462704 : Int) * 68719476736 = (45939153919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G025082P08LogArgument / pow2z q11EdgeS000G025082P08LogK)) = q11EdgeS000G025082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P08LogUp_exact : rup (q11EdgeS000G025082P08LogArgument / pow2z q11EdgeS000G025082P08LogK) = q11EdgeS000G025082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G025082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G025082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogArgument = N3.frac (33450717011322791456471753633587314680896001) (25019134805079167728249128057097050025000000) := rfl
  have hInt10 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50038269610158335456498256114194100050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33450717011322791456471753633587314680896001 : Int) * 1 * (50038269610158335456498256114194100050000000 : Int) = (33450717011322791456471753633587314680896001 : Int) * 25019134805079167728249128057097050025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P08LogArgument / pow2z q11EdgeS000G025082P08LogK) = N3.frac (33450717011322791456471753633587314680896001) (50038269610158335456498256114194100050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50038269610158335456498256114194100050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735026462705 : Int)-1) * 50038269610158335456498256114194100050000000 < (33450717011322791456471753633587314680896001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10113881322907425270101385598534534478923775 rfl
  have hInt18 : (33450717011322791456471753633587314680896001 : Int) * 1099511627776 ≤ (735026462705 : Int) * 50038269610158335456498256114194100050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39924388287250910186396870515659565571076224 rfl
  have hBridge19 : (rup (q11EdgeS000G025082P08LogArgument / pow2z q11EdgeS000G025082P08LogK)) = N3.frac (735026462705) 1099511627776 := root129_rup_cert (735026462705 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G025082P08LogUp = N3.frac (735026462705) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735026462705 : Int) * 1099511627776 = (735026462705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G025082P08LogArgument / pow2z q11EdgeS000G025082P08LogK)) = q11EdgeS000G025082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G025082P08LogY_exact : logCoordinate q11EdgeS000G025082P08LogDown = q11EdgeS000G025082P08LogY := by
  have hBridge1 : q11EdgeS000G025082P08LogDown = N3.frac (45939153919) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45939153919 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-22780322817 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082P08LogDown - (1 : Rat)) = N3.frac (-22780322817) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((45939153919 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (114658630655 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082P08LogDown + (1 : Rat)) = N3.frac (114658630655) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-22780322817 : Int) * 68719476736 * (114658630655 : Int) = (-22780322817 : Int) * 68719476736 * (114658630655 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082P08LogDown - (1 : Rat)) / (q11EdgeS000G025082P08LogDown + (1 : Rat))) = N3.frac (-22780322817) (114658630655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082P08LogDown = ((q11EdgeS000G025082P08LogDown - (1 : Rat)) / (q11EdgeS000G025082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082P08LogDown = N3.frac (-22780322817) (114658630655) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt23 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-22780322817 : Int) * 114658630655 = (-22780322817 : Int) * 114658630655 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082P08LogDown = q11EdgeS000G025082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082P08LogH0 : Rat := ((4377989886802712460267480871586810254927887468329706882810889058393198067986160204450562210950509212838905025924 : Rat) / 4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875)
def q11EdgeS000G025082P08LogH1 : Rat := ((336592820864880187298265292807482510824492713576502213499371556583854143795246213617238123 : Rat) / 985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625)
def q11EdgeS000G025082P08LogH2 : Rat := ((5144179582062267743206116986120247304202228137046321368860559450144 : Rat) / 24993851769035310288499795559256773450044800693219741106998485796875)
def q11EdgeS000G025082P08LogH3 : Rat := ((1961418473023344406749251694697233612741326647 : Rat) / 13308151256400750497117406033783894318013698125)
def q11EdgeS000G025082P08LogH4 : Rat := ((149283105389297340358676 : Rat) / 1301513556784290867173475)
def q11EdgeS000G025082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P08LogP1 : Rat := ((518943107646730815489 : Rat) / 13146601583679705729025)
def q11EdgeS000G025082P08LogP2 : Rat := ((269301948974046446983271516349066962309121 : Rat) / 172833133200009746715810467971219406727450625)
def q11EdgeS000G025082P08LogP3 : Rat := ((139752390295912994632571823272440297681284818697392850832775169 : Rat) / 2272168342639573662590890505386979404549527335747249191545316890625)
def q11EdgeS000G025082P08LogP4 : Rat := ((72523539721219916178913966412170330737079741905239985420188276770589300816359792641 : Rat) / 29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625)
def q11EdgeS000G025082P08LogP5 : Rat := ((37635591080470985118218621723922568370032234863025761547384707205354372546360241111058977714144871016449 : Rat) / 392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625)
def q11EdgeS000G025082P08LogP6 : Rat := ((19530730593421196551482668690378786155862507311814612880622774660987255331370012607581550147743933286833881729797782102978561 : Rat) / 5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625)
theorem q11EdgeS000G025082P08LogH6_exact : hsum (q11EdgeS000G025082P08LogY ^ 2) 6 0 = q11EdgeS000G025082P08LogH6 := by
  have hBridge1 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt2 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge6 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge8 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082P08LogH5_exact : hsum (q11EdgeS000G025082P08LogY ^ 2) 5 1 = q11EdgeS000G025082P08LogH5 := by
  have hBridge1 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt2 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge6 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge8 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (518943107646730815489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 13146601583679705729025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH6)) = q11EdgeS000G025082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 5 0 q11EdgeS000G025082P08LogH6 q11EdgeS000G025082P08LogH5 q11EdgeS000G025082P08LogH6_exact hBridge32
theorem q11EdgeS000G025082P08LogH4_exact : hsum (q11EdgeS000G025082P08LogY ^ 2) 4 2 = q11EdgeS000G025082P08LogH4 := by
  have hBridge1 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt2 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge6 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge8 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogH4 = N3.frac (149283105389297340358676) (1301513556784290867173475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144612617420476763019275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (518943107646730815489 : Int) * (1 : Int) * (144612617420476763019275 : Int) = (518943107646730815489 : Int) * 13146601583679705729025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH5) = N3.frac (518943107646730815489) (144612617420476763019275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144612617420476763019275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1301513556784290867173475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 144612617420476763019275 + (518943107646730815489 : Int) * 9) * (1301513556784290867173475 : Int) = (149283105389297340358676 : Int) * 9 * 144612617420476763019275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH5)) = N3.frac (149283105389297340358676) (1301513556784290867173475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1301513556784290867173475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1301513556784290867173475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149283105389297340358676 : Int) * 1301513556784290867173475 = (149283105389297340358676 : Int) * 1301513556784290867173475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH5)) = q11EdgeS000G025082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 4 1 q11EdgeS000G025082P08LogH5 q11EdgeS000G025082P08LogH4 q11EdgeS000G025082P08LogH5_exact hBridge32
theorem q11EdgeS000G025082P08LogH3_exact : hsum (q11EdgeS000G025082P08LogY ^ 2) 3 3 = q11EdgeS000G025082P08LogH3 := by
  have hBridge1 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt2 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge6 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge8 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogH3 = N3.frac (1961418473023344406749251694697233612741326647) (13308151256400750497117406033783894318013698125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P08LogH4 = N3.frac (149283105389297340358676) (1301513556784290867173475) := rfl
  have hInt19 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1301513556784290867173475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1901164465200107213873915147683413474001956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (518943107646730815489 : Int) * (149283105389297340358676 : Int) * (1901164465200107213873915147683413474001956875 : Int) = (8607715403319598982190935287688591248481396 : Int) * 13146601583679705729025 * 1301513556784290867173475 := rfl
  have hBridge23 : ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH4) = N3.frac (8607715403319598982190935287688591248481396) (1901164465200107213873915147683413474001956875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1901164465200107213873915147683413474001956875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13308151256400750497117406033783894318013698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1901164465200107213873915147683413474001956875 + (8607715403319598982190935287688591248481396 : Int) * 7) * (13308151256400750497117406033783894318013698125 : Int) = (1961418473023344406749251694697233612741326647 : Int) * 7 * 1901164465200107213873915147683413474001956875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH4)) = N3.frac (1961418473023344406749251694697233612741326647) (13308151256400750497117406033783894318013698125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13308151256400750497117406033783894318013698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13308151256400750497117406033783894318013698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1961418473023344406749251694697233612741326647 : Int) * 13308151256400750497117406033783894318013698125 = (1961418473023344406749251694697233612741326647 : Int) * 13308151256400750497117406033783894318013698125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH4)) = q11EdgeS000G025082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 3 2 q11EdgeS000G025082P08LogH4 q11EdgeS000G025082P08LogH3 q11EdgeS000G025082P08LogH4_exact hBridge32
theorem q11EdgeS000G025082P08LogH2_exact : hsum (q11EdgeS000G025082P08LogY ^ 2) 2 4 = q11EdgeS000G025082P08LogH2 := by
  have hBridge1 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt2 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge6 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge8 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogH2 = N3.frac (5144179582062267743206116986120247304202228137046321368860559450144) (24993851769035310288499795559256773450044800693219741106998485796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P08LogH3 = N3.frac (1961418473023344406749251694697233612741326647) (13308151256400750497117406033783894318013698125) := rfl
  have hInt19 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13308151256400750497117406033783894318013698125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24993851769035310288499795559256773450044800693219741106998485796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (518943107646730815489 : Int) * (1961418473023344406749251694697233612741326647 : Int) * (24993851769035310288499795559256773450044800693219741106998485796875 : Int) = (145409228255205685506157874268892614193267998402373147460862290769 : Int) * 13146601583679705729025 * 13308151256400750497117406033783894318013698125 := rfl
  have hBridge23 : ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH3) = N3.frac (145409228255205685506157874268892614193267998402373147460862290769) (24993851769035310288499795559256773450044800693219741106998485796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24993851769035310288499795559256773450044800693219741106998485796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24993851769035310288499795559256773450044800693219741106998485796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24993851769035310288499795559256773450044800693219741106998485796875 + (145409228255205685506157874268892614193267998402373147460862290769 : Int) * 5) * (24993851769035310288499795559256773450044800693219741106998485796875 : Int) = (5144179582062267743206116986120247304202228137046321368860559450144 : Int) * 5 * 24993851769035310288499795559256773450044800693219741106998485796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH3)) = N3.frac (5144179582062267743206116986120247304202228137046321368860559450144) (24993851769035310288499795559256773450044800693219741106998485796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24993851769035310288499795559256773450044800693219741106998485796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24993851769035310288499795559256773450044800693219741106998485796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5144179582062267743206116986120247304202228137046321368860559450144 : Int) * 24993851769035310288499795559256773450044800693219741106998485796875 = (5144179582062267743206116986120247304202228137046321368860559450144 : Int) * 24993851769035310288499795559256773450044800693219741106998485796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH3)) = q11EdgeS000G025082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 2 3 q11EdgeS000G025082P08LogH3 q11EdgeS000G025082P08LogH2 q11EdgeS000G025082P08LogH3_exact hBridge32
theorem q11EdgeS000G025082P08LogH1_exact : hsum (q11EdgeS000G025082P08LogY ^ 2) 1 5 = q11EdgeS000G025082P08LogH1 := by
  have hBridge1 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt2 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge6 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge8 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogH1 = N3.frac (336592820864880187298265292807482510824492713576502213499371556583854143795246213617238123) (985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P08LogH2 = N3.frac (5144179582062267743206116986120247304202228137046321368860559450144) (24993851769035310288499795559256773450044800693219741106998485796875) := rfl
  have hInt19 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24993851769035310288499795559256773450044800693219741106998485796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (328584211249055424859502530495113304755999430999434111478212215259454057771261029941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (518943107646730815489 : Int) * (5144179582062267743206116986120247304202228137046321368860559450144 : Int) * (328584211249055424859502530495113304755999430999434111478212215259454057771261029941796875 : Int) = (2669536538608254146254254104123068689497760859022700673719780441466695341328394558480416 : Int) * 13146601583679705729025 * 24993851769035310288499795559256773450044800693219741106998485796875 := rfl
  have hBridge23 : ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH2) = N3.frac (2669536538608254146254254104123068689497760859022700673719780441466695341328394558480416) (328584211249055424859502530495113304755999430999434111478212215259454057771261029941796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (328584211249055424859502530495113304755999430999434111478212215259454057771261029941796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 328584211249055424859502530495113304755999430999434111478212215259454057771261029941796875 + (2669536538608254146254254104123068689497760859022700673719780441466695341328394558480416 : Int) * 3) * (985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625 : Int) = (336592820864880187298265292807482510824492713576502213499371556583854143795246213617238123 : Int) * 3 * 328584211249055424859502530495113304755999430999434111478212215259454057771261029941796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH2)) = N3.frac (336592820864880187298265292807482510824492713576502213499371556583854143795246213617238123) (985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (336592820864880187298265292807482510824492713576502213499371556583854143795246213617238123 : Int) * 985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625 = (336592820864880187298265292807482510824492713576502213499371556583854143795246213617238123 : Int) * 985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH2)) = q11EdgeS000G025082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 1 4 q11EdgeS000G025082P08LogH2 q11EdgeS000G025082P08LogH1 q11EdgeS000G025082P08LogH2_exact hBridge32
theorem q11EdgeS000G025082P08LogH0_exact : hsum (q11EdgeS000G025082P08LogY ^ 2) 0 6 = q11EdgeS000G025082P08LogH0 := by
  have hBridge1 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt2 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge6 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge8 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082P08LogH0 = N3.frac (4377989886802712460267480871586810254927887468329706882810889058393198067986160204450562210950509212838905025924) (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082P08LogH1 = N3.frac (336592820864880187298265292807482510824492713576502213499371556583854143795246213617238123) (985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625) := rfl
  have hInt19 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (518943107646730815489 : Int) * (336592820864880187298265292807482510824492713576502213499371556583854143795246213617238123 : Int) * (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 : Int) = (58224174823733433701663528190488633169290636996293527757270332148571242198139046450615571160894689598563229049 : Int) * 13146601583679705729025 * 985752633747166274578507591485339914267998292998302334434636645778362173313783089825390625 := rfl
  have hBridge23 : ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH1) = N3.frac (58224174823733433701663528190488633169290636996293527757270332148571242198139046450615571160894689598563229049) (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 + (58224174823733433701663528190488633169290636996293527757270332148571242198139046450615571160894689598563229049 : Int) * 1) * (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 : Int) = (4377989886802712460267480871586810254927887468329706882810889058393198067986160204450562210950509212838905025924 : Int) * 1 * 4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH1)) = N3.frac (4377989886802712460267480871586810254927887468329706882810889058393198067986160204450562210950509212838905025924) (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4377989886802712460267480871586810254927887468329706882810889058393198067986160204450562210950509212838905025924 : Int) * 4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 = (4377989886802712460267480871586810254927887468329706882810889058393198067986160204450562210950509212838905025924 : Int) * 4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082P08LogY ^ 2) * q11EdgeS000G025082P08LogH1)) = q11EdgeS000G025082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 0 5 q11EdgeS000G025082P08LogH1 q11EdgeS000G025082P08LogH0 q11EdgeS000G025082P08LogH1_exact hBridge32
theorem q11EdgeS000G025082P08LogP0_exact : (q11EdgeS000G025082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P08LogP0 := by
  have hBridge1 : q11EdgeS000G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082P08LogP1_exact : (q11EdgeS000G025082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P08LogP1 := by
  have hBridge1 : q11EdgeS000G025082P08LogP1 = N3.frac (518943107646730815489) (13146601583679705729025) := rfl
  have hBridge2 : q11EdgeS000G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt4 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge8 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge10 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (518943107646730815489 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 1 * 13146601583679705729025 := rfl
  have hBridge15 : (q11EdgeS000G025082P08LogP0 * (q11EdgeS000G025082P08LogY ^ 2)) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (518943107646730815489 : Int) * 13146601583679705729025 = (518943107646730815489 : Int) * 13146601583679705729025 := rfl
  have hBridge19 : (q11EdgeS000G025082P08LogP0 * (q11EdgeS000G025082P08LogY ^ 2)) = q11EdgeS000G025082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 0 q11EdgeS000G025082P08LogP0 q11EdgeS000G025082P08LogP1 q11EdgeS000G025082P08LogP0_exact hBridge19
theorem q11EdgeS000G025082P08LogP2_exact : (q11EdgeS000G025082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P08LogP2 := by
  have hBridge1 : q11EdgeS000G025082P08LogP2 = N3.frac (269301948974046446983271516349066962309121) (172833133200009746715810467971219406727450625) := rfl
  have hBridge2 : q11EdgeS000G025082P08LogP1 = N3.frac (518943107646730815489) (13146601583679705729025) := rfl
  have hBridge3 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt4 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge8 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge10 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge9.trans hBridge8
  have hInt11 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172833133200009746715810467971219406727450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (518943107646730815489 : Int) * (518943107646730815489 : Int) * (172833133200009746715810467971219406727450625 : Int) = (269301948974046446983271516349066962309121 : Int) * 13146601583679705729025 * 13146601583679705729025 := rfl
  have hBridge15 : (q11EdgeS000G025082P08LogP1 * (q11EdgeS000G025082P08LogY ^ 2)) = N3.frac (269301948974046446983271516349066962309121) (172833133200009746715810467971219406727450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (172833133200009746715810467971219406727450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (172833133200009746715810467971219406727450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (269301948974046446983271516349066962309121 : Int) * 172833133200009746715810467971219406727450625 = (269301948974046446983271516349066962309121 : Int) * 172833133200009746715810467971219406727450625 := rfl
  have hBridge19 : (q11EdgeS000G025082P08LogP1 * (q11EdgeS000G025082P08LogY ^ 2)) = q11EdgeS000G025082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 1 q11EdgeS000G025082P08LogP1 q11EdgeS000G025082P08LogP2 q11EdgeS000G025082P08LogP1_exact hBridge19
theorem q11EdgeS000G025082P08LogP3_exact : (q11EdgeS000G025082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P08LogP3 := by
  have hBridge1 : q11EdgeS000G025082P08LogP3 = N3.frac (139752390295912994632571823272440297681284818697392850832775169) (2272168342639573662590890505386979404549527335747249191545316890625) := rfl
  have hBridge2 : q11EdgeS000G025082P08LogP2 = N3.frac (269301948974046446983271516349066962309121) (172833133200009746715810467971219406727450625) := rfl
  have hBridge3 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt4 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge8 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge10 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge9.trans hBridge8
  have hInt11 : (172833133200009746715810467971219406727450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2272168342639573662590890505386979404549527335747249191545316890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (269301948974046446983271516349066962309121 : Int) * (518943107646730815489 : Int) * (2272168342639573662590890505386979404549527335747249191545316890625 : Int) = (139752390295912994632571823272440297681284818697392850832775169 : Int) * 172833133200009746715810467971219406727450625 * 13146601583679705729025 := rfl
  have hBridge15 : (q11EdgeS000G025082P08LogP2 * (q11EdgeS000G025082P08LogY ^ 2)) = N3.frac (139752390295912994632571823272440297681284818697392850832775169) (2272168342639573662590890505386979404549527335747249191545316890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2272168342639573662590890505386979404549527335747249191545316890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2272168342639573662590890505386979404549527335747249191545316890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (139752390295912994632571823272440297681284818697392850832775169 : Int) * 2272168342639573662590890505386979404549527335747249191545316890625 = (139752390295912994632571823272440297681284818697392850832775169 : Int) * 2272168342639573662590890505386979404549527335747249191545316890625 := rfl
  have hBridge19 : (q11EdgeS000G025082P08LogP2 * (q11EdgeS000G025082P08LogY ^ 2)) = q11EdgeS000G025082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 2 q11EdgeS000G025082P08LogP2 q11EdgeS000G025082P08LogP3 q11EdgeS000G025082P08LogP2_exact hBridge19
theorem q11EdgeS000G025082P08LogP4_exact : (q11EdgeS000G025082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P08LogP4 := by
  have hBridge1 : q11EdgeS000G025082P08LogP4 = N3.frac (72523539721219916178913966412170330737079741905239985420188276770589300816359792641) (29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625) := rfl
  have hBridge2 : q11EdgeS000G025082P08LogP3 = N3.frac (139752390295912994632571823272440297681284818697392850832775169) (2272168342639573662590890505386979404549527335747249191545316890625) := rfl
  have hBridge3 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt4 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge8 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge10 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge9.trans hBridge8
  have hInt11 : (2272168342639573662590890505386979404549527335747249191545316890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139752390295912994632571823272440297681284818697392850832775169 : Int) * (518943107646730815489 : Int) * (29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625 : Int) = (72523539721219916178913966412170330737079741905239985420188276770589300816359792641 : Int) * 2272168342639573662590890505386979404549527335747249191545316890625 * 13146601583679705729025 := rfl
  have hBridge15 : (q11EdgeS000G025082P08LogP3 * (q11EdgeS000G025082P08LogY ^ 2)) = N3.frac (72523539721219916178913966412170330737079741905239985420188276770589300816359792641) (29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72523539721219916178913966412170330737079741905239985420188276770589300816359792641 : Int) * 29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625 = (72523539721219916178913966412170330737079741905239985420188276770589300816359792641 : Int) * 29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625 := rfl
  have hBridge19 : (q11EdgeS000G025082P08LogP3 * (q11EdgeS000G025082P08LogY ^ 2)) = q11EdgeS000G025082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 3 q11EdgeS000G025082P08LogP3 q11EdgeS000G025082P08LogP4 q11EdgeS000G025082P08LogP3_exact hBridge19
theorem q11EdgeS000G025082P08LogP5_exact : (q11EdgeS000G025082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P08LogP5 := by
  have hBridge1 : q11EdgeS000G025082P08LogP5 = N3.frac (37635591080470985118218621723922568370032234863025761547384707205354372546360241111058977714144871016449) (392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625) := rfl
  have hBridge2 : q11EdgeS000G025082P08LogP4 = N3.frac (72523539721219916178913966412170330737079741905239985420188276770589300816359792641) (29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625) := rfl
  have hBridge3 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt4 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge8 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge10 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge9.trans hBridge8
  have hInt11 : (29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72523539721219916178913966412170330737079741905239985420188276770589300816359792641 : Int) * (518943107646730815489 : Int) * (392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625 : Int) = (37635591080470985118218621723922568370032234863025761547384707205354372546360241111058977714144871016449 : Int) * 29871291931732311350863866408646664068727220999948555588928383205404914342841911812890625 * 13146601583679705729025 := rfl
  have hBridge15 : (q11EdgeS000G025082P08LogP4 * (q11EdgeS000G025082P08LogY ^ 2)) = N3.frac (37635591080470985118218621723922568370032234863025761547384707205354372546360241111058977714144871016449) (392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37635591080470985118218621723922568370032234863025761547384707205354372546360241111058977714144871016449 : Int) * 392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625 = (37635591080470985118218621723922568370032234863025761547384707205354372546360241111058977714144871016449 : Int) * 392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625 := rfl
  have hBridge19 : (q11EdgeS000G025082P08LogP4 * (q11EdgeS000G025082P08LogY ^ 2)) = q11EdgeS000G025082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 4 q11EdgeS000G025082P08LogP4 q11EdgeS000G025082P08LogP5 q11EdgeS000G025082P08LogP4_exact hBridge19
theorem q11EdgeS000G025082P08LogP6_exact : (q11EdgeS000G025082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P08LogP6 := by
  have hBridge1 : q11EdgeS000G025082P08LogP6 = N3.frac (19530730593421196551482668690378786155862507311814612880622774660987255331370012607581550147743933286833881729797782102978561) (5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625) := rfl
  have hBridge2 : q11EdgeS000G025082P08LogP5 = N3.frac (37635591080470985118218621723922568370032234863025761547384707205354372546360241111058977714144871016449) (392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625) := rfl
  have hBridge3 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hInt4 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge8 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge10 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge9.trans hBridge8
  have hInt11 : (392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37635591080470985118218621723922568370032234863025761547384707205354372546360241111058977714144871016449 : Int) * (518943107646730815489 : Int) * (5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625 : Int) = (19530730593421196551482668690378786155862507311814612880622774660987255331370012607581550147743933286833881729797782102978561 : Int) * 392705973816270820596892485763301965614417893757583032277601702385875165980729196181813330889964956658212890625 * 13146601583679705729025 := rfl
  have hBridge15 : (q11EdgeS000G025082P08LogP5 * (q11EdgeS000G025082P08LogY ^ 2)) = N3.frac (19530730593421196551482668690378786155862507311814612880622774660987255331370012607581550147743933286833881729797782102978561) (5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19530730593421196551482668690378786155862507311814612880622774660987255331370012607581550147743933286833881729797782102978561 : Int) * 5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625 = (19530730593421196551482668690378786155862507311814612880622774660987255331370012607581550147743933286833881729797782102978561 : Int) * 5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625 := rfl
  have hBridge19 : (q11EdgeS000G025082P08LogP5 * (q11EdgeS000G025082P08LogY ^ 2)) = q11EdgeS000G025082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08LogY ^ 2) 5 q11EdgeS000G025082P08LogP5 q11EdgeS000G025082P08LogP6 q11EdgeS000G025082P08LogP5_exact hBridge19
def q11EdgeS000G025082P08LogPositive : QI := ⟨((319333686431 : Rat) / 1099511627776), ((319333689875 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P08LogPositive_exact : logPos q11EdgeS000G025082P08LogArgument q11EdgeS000G025082P08LogK = q11EdgeS000G025082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082P08LogArgument q11EdgeS000G025082P08LogK q11EdgeS000G025082P08LogDown q11EdgeS000G025082P08LogUp q11EdgeS000G025082P08LogY q11EdgeS000G025082P08LogH0 q11EdgeS000G025082P08LogP6 q11EdgeS000G025082P08LogPositive
    q11EdgeS000G025082P08LogDown_exact q11EdgeS000G025082P08LogUp_exact q11EdgeS000G025082P08LogY_exact q11EdgeS000G025082P08LogH0_exact q11EdgeS000G025082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P08LogDown = N3.frac (45939153919) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G025082P08LogUp = N3.frac (735026462705) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082P08LogY = N3.frac (-22780322817) (114658630655) := rfl
  have hBridge7 : q11EdgeS000G025082P08LogH0 = N3.frac (4377989886802712460267480871586810254927887468329706882810889058393198067986160204450562210950509212838905025924) (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875) := rfl
  have hBridge8 : q11EdgeS000G025082P08LogP6 = N3.frac (19530730593421196551482668690378786155862507311814612880622774660987255331370012607581550147743933286833881729797782102978561) (5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (45939153919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45939153918 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (114658630655 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114658630654 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-22780322817 : Int) * 1 < (0 : Int) * 114658630655 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22780322816 rfl
  have hBridge16 : q11EdgeS000G025082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G025082P08LogY) = N3.frac (22780322817) (114658630655) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-22780322817) (114658630655))
  have hInt18 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-22780322817 : Int) * (4377989886802712460267480871586810254927887468329706882810889058393198067986160204450562210950509212838905025924 : Int) * (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 : Int) = (-99732022910927077836121500422120060646583341584399586581418841112970215305745442545662527282593852279002817507352473707908 : Int) * 114658630655 * 4319765711978979026565817343396321621758596831333413355053618726244626825788021157999946639789614523240341796875 := rfl
  have hBridge22 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0) = N3.frac (-99732022910927077836121500422120060646583341584399586581418841112970215305745442545662527282593852279002817507352473707908) (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-99732022910927077836121500422120060646583341584399586581418841112970215305745442545662527282593852279002817507352473707908 : Int) * (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 : Int) = (-199464045821854155672243000844240121293166683168799173162837682225940430611490885091325054565187704558005635014704947415816 : Int) * 1 * 495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) = N3.frac (-199464045821854155672243000844240121293166683168799173162837682225940430611490885091325054565187704558005635014704947415816) (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (591953728151970616755835376638212833252015008598142196209289917600701192096098691982802553572762691958441689765747982366945856399938831787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22780322817 : Int) * (19530730593421196551482668690378786155862507311814612880622774660987255331370012607581550147743933286833881729797782102978561 : Int) * (591953728151970616755835376638212833252015008598142196209289917600701192096098691982802553572762691958441689765747982366945856399938831787109375 : Int) = (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337 : Int) * 114658630655 * 5162748977293467021441076677737276377138807445826130306922161607605858705221414559573719109080377774536415160763703979950918212890625 := rfl
  have hBridge32 : ((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) = N3.frac (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337) (591953728151970616755835376638212833252015008598142196209289917600701192096098691982802553572762691958441689765747982366945856399938831787109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (114658630655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-22780322817 : Int) * (-22780322817 : Int) * (13146601583679705729025 : Int) = (518943107646730815489 : Int) * 114658630655 * 114658630655 := rfl
  have hBridge37 : (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) = N3.frac (518943107646730815489) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G025082P08LogY ^ 2) = (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogY) := pow_two q11EdgeS000G025082P08LogY
  have hBridge39 : (q11EdgeS000G025082P08LogY ^ 2) = N3.frac (518943107646730815489) (13146601583679705729025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 13146601583679705729025 - (518943107646730815489 : Int) * 1) * (13146601583679705729025 : Int) = (12627658476032974913536 : Int) * 1 * 13146601583679705729025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2)) = N3.frac (12627658476032974913536) (13146601583679705729025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (591953728151970616755835376638212833252015008598142196209289917600701192096098691982802553572762691958441689765747982366945856399938831787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (13146601583679705729025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (568587209792457830342132391364069230227443163218531921992648754326658194708758385098843827732084786936937244421709456076459620905779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12627658476032974913536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337 : Int) * 13146601583679705729025 * (568587209792457830342132391364069230227443163218531921992648754326658194708758385098843827732084786936937244421709456076459620905779200000000000 : Int) = (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337 : Int) * 591953728151970616755835376638212833252015008598142196209289917600701192096098691982802553572762691958441689765747982366945856399938831787109375 * (12627658476032974913536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))) = N3.frac (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337) (568587209792457830342132391364069230227443163218531921992648754326658194708758385098843827732084786936937244421709456076459620905779200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (568587209792457830342132391364069230227443163218531921992648754326658194708758385098843827732084786936937244421709456076459620905779200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337 : Int) * (284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000 : Int) = (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337 : Int) * 1 * 568587209792457830342132391364069230227443163218531921992648754326658194708758385098843827732084786936937244421709456076459620905779200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2)))) = N3.frac (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337) (284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G025082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G025082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G025082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G025082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735026462705 : Int) * 68719476736 - (45939153919 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G025082P08LogUp - q11EdgeS000G025082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735026462704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (45939153919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (735026462704 : Int) = (1 : Int) * 1099511627776 * (45939153919 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G025082P08LogUp - q11EdgeS000G025082P08LogDown) / q11EdgeS000G025082P08LogDown) = N3.frac (1) (735026462704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (625445930771703613376345630500476153250187479540385114191913629759324014179634223608728210505293265630630968863880401684105582996357120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-199464045821854155672243000844240121293166683168799173162837682225940430611490885091325054565187704558005635014704947415816 : Int) * 284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000 - (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337 : Int) * 495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125) * (625445930771703613376345630500476153250187479540385114191913629759324014179634223608728210505293265630630968863880401684105582996357120000000000 : Int) = (-251876385867432597551478153603495018077966649466204240148014075392699208705190884000700364852468195554621981688514085926149445618849260906166479 : Int) * 495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 * 284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) = N3.frac (-251876385867432597551478153603495018077966649466204240148014075392699208705190884000700364852468195554621981688514085926149445618849260906166479) (625445930771703613376345630500476153250187479540385114191913629759324014179634223608728210505293265630630968863880401684105582996357120000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G025082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (625445930771703613376345630500476153250187479540385114191913629759324014179634223608728210505293265630630968863880401684105582996357120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-251876385867432597551478153603495018077966649466204240148014075392699208705190884000700364852468195554621981688514085926149445618849260906166479 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 625445930771703613376345630500476153250187479540385114191913629759324014179634223608728210505293265630630968863880401684105582996357120000000000) * (30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 : Int) = (8869614142561743217075744153489590348826841242481813296513141386331653601788420697546523359579789588060739430665158586517753639336932405104857546007373 : Int) * 625445930771703613376345630500476153250187479540385114191913629759324014179634223608728210505293265630630968863880401684105582996357120000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) + ((q11EdgeS000G025082P08LogK : Rat) * L2.lo)) = N3.frac (8869614142561743217075744153489590348826841242481813296513141386331653601788420697546523359579789588060739430665158586517753639336932405104857546007373) (30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-199464045821854155672243000844240121293166683168799173162837682225940430611490885091325054565187704558005635014704947415816 : Int) * 284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000 + (444916347769992833893182352747487370639158393630159759478473090779537412371413194074067654018880844527387681657991844436476756810126337 : Int) * 495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125) * (3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000 : Int) = (-1259381919549003336817548422367463329945111093269536540876555668437088046376131347832411554632852589357731328840041433154926650491757654708052981 : Int) * 495298421285930865331001483824672144114809565654911173037537247253674222396333747278441280281345738525038263883849658203125 * 284293604896228915171066195682034615113721581609265960996324377163329097354379192549421913866042393468468622210854728038229810452889600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) = N3.frac (-1259381919549003336817548422367463329945111093269536540876555668437088046376131347832411554632852589357731328840041433154926650491757654708052981) (3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735026462704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1259381919549003336817548422367463329945111093269536540876555668437088046376131347832411554632852589357731328840041433154926650491757654708052981 : Int) * 735026462704 + (1 : Int) * 3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000) * (3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000 : Int) = (-1259381919544748755775181415704436066769202213555745928969044051817125607461458554630350586243128520748401829588373419913867146042631254708052981 : Int) * 3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000 * 735026462704 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) + ((q11EdgeS000G025082P08LogUp - q11EdgeS000G025082P08LogDown) / q11EdgeS000G025082P08LogDown)) = N3.frac (-1259381919544748755775181415704436066769202213555745928969044051817125607461458554630350586243128520748401829588373419913867146042631254708052981) (3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G025082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1259381919544748755775181415704436066769202213555745928969044051817125607461458554630350586243128520748401829588373419913867146042631254708052981 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000) * (30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 : Int) = (8869614238190788451307546711760074154368958058182766934572489653363610258384665165534295411241026191017299195379255032270031343398792286268919478770867 : Int) * 3127229653858518066881728152502380766250937397701925570959568148796620070898171118043641052526466328153154844319402008420527914981785600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) + ((q11EdgeS000G025082P08LogUp - q11EdgeS000G025082P08LogDown) / q11EdgeS000G025082P08LogDown)) + ((q11EdgeS000G025082P08LogK : Rat) * L2.hi)) = N3.frac (8869614238190788451307546711760074154368958058182766934572489653363610258384665165534295411241026191017299195379255032270031343398792286268919478770867) (30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319333686431 : Int) * 30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 ≤ (8869614142561743217075744153489590348826841242481813296513141386331653601788420697546523359579789588060739430665158586517753639336932405104857546007373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10234627425862905950594835354723475685045575724275109108063950650480406642737990836989266025909087044611959371392041800574454257660572375163496927592448 rfl
  have hInt115 : (8869614142561743217075744153489590348826841242481813296513141386331653601788420697546523359579789588060739430665158586517753639336932405104857546007373 : Int) * 1099511627776 < ((319333686431 : Int)+1) * 30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20304724662599184546297041134557586485373734800157757795838082052611586237126961487655666127669685691258693405164618437907263662083427624836503072407551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) + ((q11EdgeS000G025082P08LogK : Rat) * L2.lo))) = N3.frac (319333686431) 1099511627776 := root129_rdn_cert (319333686431 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319333689875 : Int)-1) * 30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 < (8869614238190788451307546711760074154368958058182766934572489653363610258384665165534295411241026191017299195379255032270031343398792286268919478770867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8492575005829752902484823086686333087456769120057517751356733609164323873377508870173283492034198559778200008953779960667221515796229780029450896801791 rfl
  have hInt119 : (8869614238190788451307546711760074154368958058182766934572489653363610258384665165534295411241026191017299195379255032270031343398792286268919478770867 : Int) * 1099511627776 ≤ (319333689875 : Int) * 30539352088462090496891876489281062170419310524432866903902032703091992879864952324644932153578772735870652776556660238481717919744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22046777082632337594407053402594729082962541404375349152545299093927669006487443454471648661544574176092452767602880277814496403947770219970549103198208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) + ((q11EdgeS000G025082P08LogUp - q11EdgeS000G025082P08LogDown) / q11EdgeS000G025082P08LogDown)) + ((q11EdgeS000G025082P08LogK : Rat) * L2.hi))) = N3.frac (319333689875) 1099511627776 := root129_rup_cert (319333689875 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G025082P08LogPositive.lo = N3.frac (319333686431) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G025082P08LogPositive.hi = N3.frac (319333689875) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319333686431 : Int) * 1099511627776 = (319333686431 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) + ((q11EdgeS000G025082P08LogK : Rat) * L2.lo))) = q11EdgeS000G025082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319333689875 : Int) * 1099511627776 = (319333689875 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G025082P08LogY * q11EdgeS000G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G025082P08LogY) * q11EdgeS000G025082P08LogP6) / ((1 : Rat) - (q11EdgeS000G025082P08LogY ^ 2))))) + ((q11EdgeS000G025082P08LogUp - q11EdgeS000G025082P08LogDown) / q11EdgeS000G025082P08LogDown)) + ((q11EdgeS000G025082P08LogK : Rat) * L2.hi))) = q11EdgeS000G025082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G025082P08LogValue : QI := ⟨((319333686431 : Rat) / 1099511627776), ((319333689875 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G025082P08LogValue_exact : logI q11EdgeS000G025082P08LogArgument = q11EdgeS000G025082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082P08LogArgument q11EdgeS000G025082P08LogK q11EdgeS000G025082P08LogPositive q11EdgeS000G025082P08LogValue q11EdgeS000G025082P08LogK_exact q11EdgeS000G025082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P08LogArgument = N3.frac (33450717011322791456471753633587314680896001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (33450717011322791456471753633587314680896001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33450717011322791456471753633587314680896000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P08LogPositive.lo = N3.frac (319333686431) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G025082P08LogPositive.hi = N3.frac (319333689875) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G025082P08LogValue.lo = N3.frac (319333686431) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G025082P08LogValue.hi = N3.frac (319333689875) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319333686431 : Int) * 1099511627776 = (319333686431 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G025082P08LogPositive.lo = q11EdgeS000G025082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319333689875 : Int) * 1099511627776 = (319333689875 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G025082P08LogPositive.hi = q11EdgeS000G025082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082P08AtanMagnitude : Rat := ((5779321257067011551999 : Rat) / 223970576050000000000)
def q11EdgeS000G025082P08AtanReduced : Rat := ((223970576050000000000 : Rat) / 5779321257067011551999)
def q11EdgeS000G025082P08AtanRatio : Rat := ((223970576050000000000 : Rat) / 5779321257067011551999)
def q11EdgeS000G025082P08AtanDown : Rat := ((42610237723 : Rat) / 1099511627776)
def q11EdgeS000G025082P08AtanUp : Rat := ((10652559431 : Rat) / 274877906944)
def q11EdgeS000G025082P08AtanIndex : Nat := 0
theorem q11EdgeS000G025082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082P08AtanArgument = q11EdgeS000G025082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082P08AtanArgument = N3.frac (5779321257067011551999) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (5779321257067011551999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5779321257067011551999 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082P08AtanMagnitude = N3.frac (5779321257067011551999) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5779321257067011551999 : Int) * 223970576050000000000 = (5779321257067011551999 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082P08AtanArgument = q11EdgeS000G025082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082P08AtanMagnitude = q11EdgeS000G025082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G025082P08AtanMagnitude = N3.frac (5779321257067011551999) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (5779321257067011551999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5555350681017011551998 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (5779321257067011551999 : Int) = (223970576050000000000 : Int) * 1 * (5779321257067011551999 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082P08AtanMagnitude) = N3.frac (223970576050000000000) (5779321257067011551999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082P08AtanReduced = N3.frac (223970576050000000000) (5779321257067011551999) := rfl
  have hInt14 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 5779321257067011551999 = (223970576050000000000 : Int) * 5779321257067011551999 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082P08AtanMagnitude) = q11EdgeS000G025082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082P08AtanIndex_exact : atIdx q11EdgeS000G025082P08AtanReduced = q11EdgeS000G025082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G025082P08AtanReduced = N3.frac (223970576050000000000) (5779321257067011551999) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5779321257067011551999 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5779321257067011551998 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 5779321257067011551999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3987556648667011551998 rfl
  have hBridge13 : q11EdgeS000G025082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082P08AtanIndex]
theorem q11EdgeS000G025082P08AtanRatio_exact : (q11EdgeS000G025082P08AtanReduced - (q11EdgeS000G025082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082P08AtanReduced * ((q11EdgeS000G025082P08AtanIndex : Rat) / 4)) = q11EdgeS000G025082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G025082P08AtanReduced = N3.frac (223970576050000000000) (5779321257067011551999) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 5779321257067011551999) * (5779321257067011551999 : Int) = (223970576050000000000 : Int) * 5779321257067011551999 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082P08AtanReduced - ((q11EdgeS000G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (5779321257067011551999) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5779321257067011551999 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082P08AtanReduced * ((q11EdgeS000G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082P08AtanReduced * ((q11EdgeS000G025082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (5779321257067011551999 : Int) = (223970576050000000000 : Int) * 5779321257067011551999 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P08AtanReduced - ((q11EdgeS000G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P08AtanReduced * ((q11EdgeS000G025082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (5779321257067011551999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082P08AtanRatio = N3.frac (223970576050000000000) (5779321257067011551999) := rfl
  have hInt35 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5779321257067011551999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 5779321257067011551999 = (223970576050000000000 : Int) * 5779321257067011551999 := rfl
  have hBridge38 : ((q11EdgeS000G025082P08AtanReduced - ((q11EdgeS000G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082P08AtanReduced * ((q11EdgeS000G025082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082P08AtanDown_exact : rdn q11EdgeS000G025082P08AtanRatio = q11EdgeS000G025082P08AtanDown := by
  have hBridge1 : q11EdgeS000G025082P08AtanRatio = N3.frac (223970576050000000000) (5779321257067011551999) := rfl
  have hInt2 : 0 < (5779321257067011551999 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42610237723 : Int) * 5779321257067011551999 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5451344392935434141723 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((42610237723 : Int)+1) * 5779321257067011551999 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 327976864131577410275 rfl
  have hBridge5 : (rdn q11EdgeS000G025082P08AtanRatio) = N3.frac (42610237723) 1099511627776 := root129_rdn_cert (42610237723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42610237723 : Int) * 1099511627776 = (42610237723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082P08AtanRatio) = q11EdgeS000G025082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082P08AtanUp_exact : rup q11EdgeS000G025082P08AtanRatio = q11EdgeS000G025082P08AtanUp := by
  have hBridge1 : q11EdgeS000G025082P08AtanRatio = N3.frac (223970576050000000000) (5779321257067011551999) := rfl
  have hInt2 : 0 < (5779321257067011551999 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42610237724 : Int)-1) * 5779321257067011551999 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5451344392935434141722 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (42610237724 : Int) * 5779321257067011551999 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 327976864131577410276 rfl
  have hBridge5 : (rup q11EdgeS000G025082P08AtanRatio) = N3.frac (42610237724) 1099511627776 := root129_rup_cert (42610237724 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082P08AtanUp = N3.frac (10652559431) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42610237724 : Int) * 274877906944 = (10652559431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082P08AtanRatio) = q11EdgeS000G025082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082P08AtanH0 : Rat := ((8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G025082P08AtanH1 : Rat := ((2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G025082P08AtanH2 : Rat := ((1223113041242726340201120643874051106011740490781072562946181677530775258413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G025082P08AtanH3 : Rat := ((144519857484086686244501631741898048754795857105999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G025082P08AtanH4 : Rat := ((13281843324531625771745375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G025082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082P08AtanP1 : Rat := ((1815632358810572224729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G025082P08AtanP2 : Rat := ((3296520862360042484085067693466120479123441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G025082P08AtanP3 : Rat := ((5985269949195025629628290162597302415004380849855712971183772489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G025082P08AtanP4 : Rat := ((10867049795974998164115087858732720722606339146217677517390327877241492197111715680481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G025082P08AtanP5 : Rat := ((19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G025082P08AtanP6 : Rat := ((35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G025082P08AtanH6_exact : hsum (-q11EdgeS000G025082P08AtanDown ^ 2) 6 0 = q11EdgeS000G025082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge8 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (-1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082P08AtanH5_exact : hsum (-q11EdgeS000G025082P08AtanDown ^ 2) 5 1 = q11EdgeS000G025082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge8 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (-1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1815632358810572224729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH6)) = q11EdgeS000G025082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P08AtanDown ^ 2) 5 0 q11EdgeS000G025082P08AtanH6 q11EdgeS000G025082P08AtanH5 q11EdgeS000G025082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6fb57089122e721 : q11EdgeS000G025082P08AtanH4 = N3.frac (13281843324531625771745375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanH4_exact : hsum (-q11EdgeS000G025082P08AtanDown ^ 2) 4 2 = q11EdgeS000G025082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge8 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (-1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P08AtanH4 = N3.frac (13281843324531625771745375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6fb57089122e721
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1815632358810572224729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1815632358810572224729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH5) = N3.frac (-1815632358810572224729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1815632358810572224729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281843324531625771745375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH5)) = N3.frac (13281843324531625771745375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281843324531625771745375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281843324531625771745375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH5)) = q11EdgeS000G025082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P08AtanDown ^ 2) 4 1 q11EdgeS000G025082P08AtanH5 q11EdgeS000G025082P08AtanH4 q11EdgeS000G025082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cfb8edf1d723102 : q11EdgeS000G025082P08AtanH3 = N3.frac (144519857484086686244501631741898048754795857105999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanH3_exact : hsum (-q11EdgeS000G025082P08AtanDown ^ 2) 3 3 = q11EdgeS000G025082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge8 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (-1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P08AtanH3 = N3.frac (144519857484086686244501631741898048754795857105999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cfb8edf1d723102
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P08AtanH4 = N3.frac (13281843324531625771745375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6fb57089122e721
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1815632358810572224729 : Int) * (13281843324531625771745375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24114944524671808237595242430567170163066378375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH4) = N3.frac (-24114944524671808237595242430567170163066378375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24114944524671808237595242430567170163066378375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144519857484086686244501631741898048754795857105999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH4)) = N3.frac (144519857484086686244501631741898048754795857105999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144519857484086686244501631741898048754795857105999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144519857484086686244501631741898048754795857105999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH4)) = q11EdgeS000G025082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P08AtanDown ^ 2) 3 2 q11EdgeS000G025082P08AtanH4 q11EdgeS000G025082P08AtanH3 q11EdgeS000G025082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1038f80c6b823594 : q11EdgeS000G025082P08AtanH2 = N3.frac (1223113041242726340201120643874051106011740490781072562946181677530775258413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanH2_exact : hsum (-q11EdgeS000G025082P08AtanDown ^ 2) 2 4 = q11EdgeS000G025082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge8 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (-1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P08AtanH2 = N3.frac (1223113041242726340201120643874051106011740490781072562946181677530775258413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1038f80c6b823594
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P08AtanH3 = N3.frac (144519857484086686244501631741898048754795857105999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1cfb8edf1d723102
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1815632358810572224729 : Int) * (144519857484086686244501631741898048754795857105999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-262394929738800040020904828158285091341169950746275006418283993002049271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH3) = N3.frac (-262394929738800040020904828158285091341169950746275006418283993002049271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-262394929738800040020904828158285091341169950746275006418283993002049271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223113041242726340201120643874051106011740490781072562946181677530775258413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH3)) = N3.frac (1223113041242726340201120643874051106011740490781072562946181677530775258413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223113041242726340201120643874051106011740490781072562946181677530775258413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223113041242726340201120643874051106011740490781072562946181677530775258413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH3)) = q11EdgeS000G025082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P08AtanDown ^ 2) 2 3 q11EdgeS000G025082P08AtanH3 q11EdgeS000G025082P08AtanH2 q11EdgeS000G025082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7baed1aefd07b79 : q11EdgeS000G025082P08AtanH1 = N3.frac (2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanH1_exact : hsum (-q11EdgeS000G025082P08AtanDown ^ 2) 1 5 = q11EdgeS000G025082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge8 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (-1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P08AtanH1 = N3.frac (2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7baed1aefd07b79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P08AtanH2 = N3.frac (1223113041242726340201120643874051106011740490781072562946181677530775258413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1038f80c6b823594
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1815632358810572224729 : Int) * (1223113041242726340201120643874051106011740490781072562946181677530775258413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2220723616163503934343240689345672134224522893234695555236903568503665473052392300429935283895077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH2) = N3.frac (-2220723616163503934343240689345672134224522893234695555236903568503665473052392300429935283895077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2220723616163503934343240689345672134224522893234695555236903568503665473052392300429935283895077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH2)) = N3.frac (2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH2)) = q11EdgeS000G025082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P08AtanDown ^ 2) 1 4 q11EdgeS000G025082P08AtanH2 q11EdgeS000G025082P08AtanH1 q11EdgeS000G025082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e61187d850105c97 : q11EdgeS000G025082P08AtanH0 = N3.frac (8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanH0_exact : hsum (-q11EdgeS000G025082P08AtanDown ^ 2) 0 6 = q11EdgeS000G025082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge8 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (-1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082P08AtanH0 = N3.frac (8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e61187d850105c97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082P08AtanH1 = N3.frac (2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7baed1aefd07b79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1815632358810572224729 : Int) * (2464844302872487641231906829936487020231899200428699253733596153466160117803587442976091275127850203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4475251075725175239565698415033793228140504993852876405313536512575997261497987561254857734194024145180616636952764269987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH1) = N3.frac (-4475251075725175239565698415033793228140504993852876405313536512575997261497987561254857734194024145180616636952764269987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4475251075725175239565698415033793228140504993852876405313536512575997261497987561254857734194024145180616636952764269987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH1)) = N3.frac (8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082P08AtanDown ^ 2)) * q11EdgeS000G025082P08AtanH1)) = q11EdgeS000G025082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082P08AtanDown ^ 2) 0 5 q11EdgeS000G025082P08AtanH1 q11EdgeS000G025082P08AtanH0 q11EdgeS000G025082P08AtanH1_exact hBridge33
theorem q11EdgeS000G025082P08AtanP0_exact : (q11EdgeS000G025082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_82812edca34a2ecb : q11EdgeS000G025082P08AtanP1 = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanP1_exact : (q11EdgeS000G025082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G025082P08AtanP1 = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82812edca34a2ecb
  have hBridge2 : q11EdgeS000G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge10 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1815632358810572224729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P08AtanP0 * (q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1815632358810572224729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1815632358810572224729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P08AtanP0 * (q11EdgeS000G025082P08AtanDown ^ 2)) = q11EdgeS000G025082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08AtanDown ^ 2) 0 q11EdgeS000G025082P08AtanP0 q11EdgeS000G025082P08AtanP1 q11EdgeS000G025082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ce5099e66f41c41f : q11EdgeS000G025082P08AtanP2 = N3.frac (3296520862360042484085067693466120479123441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanP2_exact : (q11EdgeS000G025082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G025082P08AtanP2 = N3.frac (3296520862360042484085067693466120479123441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce5099e66f41c41f
  have hBridge2 : q11EdgeS000G025082P08AtanP1 = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_82812edca34a2ecb
  have hBridge3 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge10 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1815632358810572224729 : Int) * (1815632358810572224729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3296520862360042484085067693466120479123441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P08AtanP1 * (q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (3296520862360042484085067693466120479123441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3296520862360042484085067693466120479123441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3296520862360042484085067693466120479123441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P08AtanP1 * (q11EdgeS000G025082P08AtanDown ^ 2)) = q11EdgeS000G025082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08AtanDown ^ 2) 1 q11EdgeS000G025082P08AtanP1 q11EdgeS000G025082P08AtanP2 q11EdgeS000G025082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9949efec6f81d72a : q11EdgeS000G025082P08AtanP3 = N3.frac (5985269949195025629628290162597302415004380849855712971183772489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanP3_exact : (q11EdgeS000G025082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G025082P08AtanP3 = N3.frac (5985269949195025629628290162597302415004380849855712971183772489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9949efec6f81d72a
  have hBridge2 : q11EdgeS000G025082P08AtanP2 = N3.frac (3296520862360042484085067693466120479123441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ce5099e66f41c41f
  have hBridge3 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge10 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3296520862360042484085067693466120479123441 : Int) * (1815632358810572224729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5985269949195025629628290162597302415004380849855712971183772489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P08AtanP2 * (q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (5985269949195025629628290162597302415004380849855712971183772489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5985269949195025629628290162597302415004380849855712971183772489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5985269949195025629628290162597302415004380849855712971183772489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P08AtanP2 * (q11EdgeS000G025082P08AtanDown ^ 2)) = q11EdgeS000G025082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08AtanDown ^ 2) 2 q11EdgeS000G025082P08AtanP2 q11EdgeS000G025082P08AtanP3 q11EdgeS000G025082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_570e8db4d2114f42 : q11EdgeS000G025082P08AtanP4 = N3.frac (10867049795974998164115087858732720722606339146217677517390327877241492197111715680481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanP4_exact : (q11EdgeS000G025082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G025082P08AtanP4 = N3.frac (10867049795974998164115087858732720722606339146217677517390327877241492197111715680481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_570e8db4d2114f42
  have hBridge2 : q11EdgeS000G025082P08AtanP3 = N3.frac (5985269949195025629628290162597302415004380849855712971183772489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9949efec6f81d72a
  have hBridge3 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge10 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5985269949195025629628290162597302415004380849855712971183772489 : Int) * (1815632358810572224729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10867049795974998164115087858732720722606339146217677517390327877241492197111715680481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P08AtanP3 * (q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (10867049795974998164115087858732720722606339146217677517390327877241492197111715680481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10867049795974998164115087858732720722606339146217677517390327877241492197111715680481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10867049795974998164115087858732720722606339146217677517390327877241492197111715680481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P08AtanP3 * (q11EdgeS000G025082P08AtanDown ^ 2)) = q11EdgeS000G025082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08AtanDown ^ 2) 3 q11EdgeS000G025082P08AtanP3 q11EdgeS000G025082P08AtanP4 q11EdgeS000G025082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d4c0bb2160b72c35 : q11EdgeS000G025082P08AtanP5 = N3.frac (19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanP5_exact : (q11EdgeS000G025082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G025082P08AtanP5 = N3.frac (19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4c0bb2160b72c35
  have hBridge2 : q11EdgeS000G025082P08AtanP4 = N3.frac (10867049795974998164115087858732720722606339146217677517390327877241492197111715680481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_570e8db4d2114f42
  have hBridge3 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge10 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10867049795974998164115087858732720722606339146217677517390327877241492197111715680481 : Int) * (1815632358810572224729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P08AtanP4 * (q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P08AtanP4 * (q11EdgeS000G025082P08AtanDown ^ 2)) = q11EdgeS000G025082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08AtanDown ^ 2) 4 q11EdgeS000G025082P08AtanP4 q11EdgeS000G025082P08AtanP5 q11EdgeS000G025082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c1437279e99a8198 : q11EdgeS000G025082P08AtanP6 = N3.frac (35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanP6_exact : (q11EdgeS000G025082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G025082P08AtanP6 = N3.frac (35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1437279e99a8198
  have hBridge2 : q11EdgeS000G025082P08AtanP5 = N3.frac (19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d4c0bb2160b72c35
  have hBridge3 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42610237723 : Int) * (42610237723 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1815632358810572224729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082P08AtanDown ^ 2) = (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanDown) := pow_two q11EdgeS000G025082P08AtanDown
  have hBridge10 : (q11EdgeS000G025082P08AtanDown ^ 2) = N3.frac (1815632358810572224729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19730567254378033555122227763876518036589489756504969417210932301127668667002929468177830171475598290814649 : Int) * (1815632358810572224729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082P08AtanP5 * (q11EdgeS000G025082P08AtanDown ^ 2)) = N3.frac (35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082P08AtanP5 * (q11EdgeS000G025082P08AtanDown ^ 2)) = q11EdgeS000G025082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082P08AtanDown ^ 2) 5 q11EdgeS000G025082P08AtanP5 q11EdgeS000G025082P08AtanP6 q11EdgeS000G025082P08AtanP5_exact hBridge19
def q11EdgeS000G025082P08AtanSeries : QI := ⟨((5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Rat) / (45045 * 2 ^ 520)), ((5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G025082P08AtanShifted : QI := ⟨((5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Rat) / (45045 * 2 ^ 520)), ((5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G025082P08AtanPositive : QI := ⟨((4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G025082P08AtanValue : QI := ⟨((421129975183 : Rat) / 274877906944), ((842259950367 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c8298ec98b3d7312 : q11EdgeS000G025082P08AtanSeries.lo = N3.frac (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30edb8648d9e703d : q11EdgeS000G025082P08AtanSeries.hi = N3.frac (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanSeries_exact : atser q11EdgeS000G025082P08AtanRatio = q11EdgeS000G025082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082P08AtanRatio q11EdgeS000G025082P08AtanDown q11EdgeS000G025082P08AtanUp q11EdgeS000G025082P08AtanH0 q11EdgeS000G025082P08AtanP6 q11EdgeS000G025082P08AtanSeries
    q11EdgeS000G025082P08AtanDown_exact q11EdgeS000G025082P08AtanUp_exact q11EdgeS000G025082P08AtanH0_exact q11EdgeS000G025082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P08AtanDown = N3.frac (42610237723) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082P08AtanUp = N3.frac (10652559431) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G025082P08AtanH0 = N3.frac (8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e61187d850105c97
  have hBridge7 : q11EdgeS000G025082P08AtanP6 = N3.frac (35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c1437279e99a8198
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42610237723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42610237723 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42610237723 : Int) * (8943020576495413087918194232575402351324290067159406595552921133900768013026856751830466291381483561780223874248617300277853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (381064232726150057895279755426925444712301163625869950372124084142582439327348726978963784069703200647872096361893641168889790282048719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanH0) = N3.frac (381064232726150057895279755426925444712301163625869950372124084142582439327348726978963784069703200647872096361893641168889790282048719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42610237723 : Int) * (35823456364737024681636053297103826875686545690780401197317760357327567098498507370085150169340961476101486168134281965713255121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1526445991760962016064230623557092010586040080716854144407023598795673059048254755399995787467772074738069308897798101944953535957957129483 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanP6) = N3.frac (1526445991760962016064230623557092010586040080716854144407023598795673059048254755399995787467772074738069308897798101944953535957957129483) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1526445991760962016064230623557092010586040080716854144407023598795673059048254755399995787467772074738069308897798101944953535957957129483 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1526445991760962016064230623557092010586040080716854144407023598795673059048254755399995787467772074738069308897798101944953535957957129483 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanP6) / (13 : Rat)) = N3.frac (1526445991760962016064230623557092010586040080716854144407023598795673059048254755399995787467772074738069308897798101944953535957957129483) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((381064232726150057895279755426925444712301163625869950372124084142582439327348726978963784069703200647872096361893641168889790282048719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1526445991760962016064230623557092010586040080716854144407023598795673059048254755399995787467772074738069308897798101944953535957957129483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanH0) - ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanP6) / (13 : Rat))) = N3.frac (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((381064232726150057895279755426925444712301163625869950372124084142582439327348726978963784069703200647872096361893641168889790282048719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1526445991760962016064230623557092010586040080716854144407023598795673059048254755399995787467772074738069308897798101944953535957957129483 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5988819068365649837559171111398781710568405497718170579003948530168878092443775587032367483680672889375982720337309761248829497301170768408169915570595302109667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanH0) + ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanP6) / (13 : Rat))) = N3.frac (5988819068365649837559171111398781710568405497718170579003948530168878092443775587032367483680672889375982720337309761248829497301170768408169915570595302109667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10652559431 : Int) * 1099511627776 - (42610237723 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G025082P08AtanUp - q11EdgeS000G025082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5988819068365649837559171111398781710568405497718170579003948530168878092443775587032367483680672889375982720337309761248829497301170768408169915570595302109667 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanH0) + ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P08AtanUp - q11EdgeS000G025082P08AtanDown)) = N3.frac (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082P08AtanSeries.lo = N3.frac (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8298ec98b3d7312
  have hBridge52 : q11EdgeS000G025082P08AtanSeries.hi = N3.frac (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30edb8648d9e703d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanH0) - ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanP6) / (13 : Rat))) = q11EdgeS000G025082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanH0) + ((q11EdgeS000G025082P08AtanDown * q11EdgeS000G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G025082P08AtanUp - q11EdgeS000G025082P08AtanDown)) = q11EdgeS000G025082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4eb1f1a7b4c7d19f : q11EdgeS000G025082P08AtanShifted.lo = N3.frac (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a8d7b730be9a688 : q11EdgeS000G025082P08AtanShifted.hi = N3.frac (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanShifted_exact : atanS q11EdgeS000G025082P08AtanReduced = q11EdgeS000G025082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082P08AtanReduced q11EdgeS000G025082P08AtanRatio q11EdgeS000G025082P08AtanIndex q11EdgeS000G025082P08AtanSeries q11EdgeS000G025082P08AtanShifted
    q11EdgeS000G025082P08AtanIndex_exact q11EdgeS000G025082P08AtanRatio_exact q11EdgeS000G025082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P08AtanSeries.lo = N3.frac (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8298ec98b3d7312
  have hBridge5 : q11EdgeS000G025082P08AtanSeries.hi = N3.frac (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30edb8648d9e703d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082P08AtanSeries.lo) = N3.frac (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082P08AtanSeries.hi) = N3.frac (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082P08AtanShifted.lo = N3.frac (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eb1f1a7b4c7d19f
  have hBridge17 : q11EdgeS000G025082P08AtanShifted.hi = N3.frac (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8d7b730be9a688
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082P08AtanSeries.lo) = q11EdgeS000G025082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082P08AtanSeries.hi) = q11EdgeS000G025082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9083f64892208935 : q11EdgeS000G025082P08AtanPositive.lo = N3.frac (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34377d81867d01ce : q11EdgeS000G025082P08AtanPositive.hi = N3.frac (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082P08AtanPositive_exact : atanP q11EdgeS000G025082P08AtanMagnitude = q11EdgeS000G025082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082P08AtanMagnitude q11EdgeS000G025082P08AtanReduced q11EdgeS000G025082P08AtanShifted q11EdgeS000G025082P08AtanPositive
    q11EdgeS000G025082P08AtanReduced_exact q11EdgeS000G025082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P08AtanMagnitude = N3.frac (5779321257067011551999) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (5779321257067011551999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5555350681017011551998 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082P08AtanShifted.lo = N3.frac (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4eb1f1a7b4c7d19f
  have hBridge24 : q11EdgeS000G025082P08AtanShifted.hi = N3.frac (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a8d7b730be9a688
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5988819068506269001008154981461365757784438673960616182340292155659328817690100457007503826038992077788477716178204165361193258629496222472643456382217143087587 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P08AtanShifted.hi) = N3.frac (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5988819068365649826980900388495314939243287276467522945642690770801078871703102047378353184476267434454011913185649283314009186639429921929641911381952394792477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P08AtanShifted.lo) = N3.frac (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082P08AtanPositive.lo = N3.frac (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9083f64892208935
  have hBridge46 : q11EdgeS000G025082P08AtanPositive.hi = N3.frac (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34377d81867d01ce
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082P08AtanShifted.hi) = q11EdgeS000G025082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082P08AtanShifted.lo) = q11EdgeS000G025082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082P08AtanValue_exact : atanI q11EdgeS000G025082P08AtanArgument = q11EdgeS000G025082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082P08AtanArgument q11EdgeS000G025082P08AtanMagnitude q11EdgeS000G025082P08AtanPositive q11EdgeS000G025082P08AtanValue
    q11EdgeS000G025082P08AtanMagnitude_exact q11EdgeS000G025082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P08AtanArgument = N3.frac (5779321257067011551999) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (5779321257067011551999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5779321257067011551999 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082P08AtanPositive.lo = N3.frac (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9083f64892208935
  have hBridge10 : q11EdgeS000G025082P08AtanPositive.hi = N3.frac (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34377d81867d01ce
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684519900732 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 345605266880535076127538166204774524005856518488661650461310627541376171996475023744379746228931339878359969916570811891697287001794740357716294279342208960112748749737951232 rfl
  have hInt13 : (4518046937067330766438011179692545218771895041447719994378988270837237038287614378811830750963489126528481648994389417607914196771040805707232456048589025375640896452532718057 : Int) * 1099511627776 < ((1684519900732 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2603392331773099134567344431667209552226116300791535418384186565976430765184496282749958279947475715298873843813948056080506539420393410244027376225926629439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G025082P08AtanPositive.lo) = N3.frac (1684519900732) 1099511627776 := root129_rdn_cert (1684519900732 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684519900734 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 345605504935236856927912115480974369625442601099786511711086120330708903785446885503326521715835577919531808961668646899564581409167658317504056299249723065878453218101428223 rfl
  have hInt17 : (4518046937070012864346037238260879971905088070874860166009415739472712920367738898654487508762696683930217289530250298137691053247951195391312712412913267754761789792852030999 : Int) * 1099511627776 ≤ (1684519900734 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2603392093718397353766970482391009706606530218180410557134411073187098033395524420991011504460571477257702004768850221072639245013020492284239614206019115334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G025082P08AtanPositive.hi) = N3.frac (1684519900734) 1099511627776 := root129_rup_cert (1684519900734 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082P08AtanValue.lo = N3.frac (421129975183) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G025082P08AtanValue.hi = N3.frac (842259950367) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684519900732 : Int) * 274877906944 = (421129975183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082P08AtanPositive.lo) = q11EdgeS000G025082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684519900734 : Int) * 549755813888 = (842259950367 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082P08AtanPositive.hi) = q11EdgeS000G025082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082P08 : EV := ⟨⟨((-1010489773315 : Rat) / 1099511627776), ((-1010489771325 : Rat) / 1099511627776)⟩, ⟨((319333686431 : Rat) / 2199023255552), ((319333689875 : Rat) / 2199023255552)⟩, ⟨((421129975183 : Rat) / 274877906944), ((842259950367 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G025082P08AtU_exact : edge q11EdgeS000G025082P08U q11EdgeS000G025082Y = q11EdgeS000G025082P08 := by
  refine q11Edge082_exact q11EdgeS000G025082P08U q11EdgeS000G025082Y q11EdgeS000G025082P08LogArgument q11EdgeS000G025082P08AtanArgument q11EdgeS000G025082P08LogValue q11EdgeS000G025082P08AtanValue q11EdgeS000G025082P08
    q11EdgeS000G025082P08LogArgument_exact q11EdgeS000G025082P08AtanArgument_exact q11EdgeS000G025082P08LogValue_exact q11EdgeS000G025082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082P08U = N3.frac (5779321257067011551999) (5001913114507205005000) := rfl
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
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (5779321257067011551999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5779321257067011551999 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082P08LogValue.lo = N3.frac (319333686431) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G025082P08LogValue.hi = N3.frac (319333689875) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319333686431 : Int) * (2199023255552 : Int) = (319333686431 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.lo) = N3.frac (319333686431) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319333689875 : Int) * (2199023255552 : Int) = (319333689875 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.hi) = N3.frac (319333689875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082P08AtanValue.lo = N3.frac (421129975183) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G025082P08AtanValue.hi = N3.frac (842259950367) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319333686431 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879689569121 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879689569121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5779321257067011551999 : Int) * (-1879689569121 : Int) * (10999323261051877710255368437760000 : Int) = (-10863329883508127020400129796222879 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10863329883508127020400129796222879) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (421129975183 : Int) * (2148305324424194865284251648 : Int) = (147376129896341740886171875 : Int) * 1000382622901441001 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082P08AtanValue.lo) = N3.frac (147376129896341740886171875) (2148305324424194865284251648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10863329883508127020400129796222879 : Int) * 2148305324424194865284251648 + (147376129896341740886171875 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (-10108764098438857307062929796222879 : Int) * 10999323261051877710255368437760000 * 2148305324424194865284251648 := rfl
  have hBridge57 : ((q11EdgeS000G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P08AtanValue.lo)) = N3.frac (-10108764098438857307062929796222879) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319333689875 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879689565677 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879689565677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5779321257067011551999 : Int) * (-1879689565677 : Int) * (10999323261051877710255368437760000 : Int) = (-10863329863604144611061342011138323 : Int) * 5001913114507205005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10863329863604144611061342011138323) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (842259950367 : Int) * (4296610648848389730568503296 : Int) = (294752259793033435797421875 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082P08AtanValue.hi) = N3.frac (294752259793033435797421875) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10999323261051877710255368437760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10863329863604144611061342011138323 : Int) * 4296610648848389730568503296 + (294752259793033435797421875 : Int) * 10999323261051877710255368437760000) * (10999323261051877710255368437760000 : Int) = (-10108764078533979015419942011138323 : Int) * 10999323261051877710255368437760000 * 4296610648848389730568503296 := rfl
  have hBridge77 : ((q11EdgeS000G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P08AtanValue.hi)) = N3.frac (-10108764078533979015419942011138323) (10999323261051877710255368437760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1010489773315 : Int) * 10999323261051877710255368437760000 ≤ (-10108764098438857307062929796222879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 621377792894701521278420591312896 rfl
  have hInt80 : (-10108764098438857307062929796222879 : Int) * 1099511627776 < ((-1010489773315 : Int)+1) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10377945468157176188976947846447103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P08AtanValue.lo))) = N3.frac (-1010489773315) 1099511627776 := root129_rdn_cert (-1010489773315 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10999323261051877710255368437760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1010489771325 : Int)-1) * 10999323261051877710255368437760000 < (-10108764078533979015419942011138323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8612542688257492857755619244900351 rfl
  have hInt84 : (-10108764078533979015419942011138323 : Int) * 1099511627776 ≤ (-1010489771325 : Int) * 10999323261051877710255368437760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2386780572794384852499749192859648 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P08AtanValue.hi))) = N3.frac (-1010489771325) 1099511627776 := root129_rup_cert (-1010489771325 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082P08.g.lo = N3.frac (-1010489773315) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1010489773315 : Int) * 1099511627776 = (-1010489773315 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P08AtanValue.lo))) = q11EdgeS000G025082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082P08.g.hi = N3.frac (-1010489771325) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1010489771325 : Int) * 1099511627776 = (-1010489771325 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082P08AtanValue.hi))) = q11EdgeS000G025082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082P08.l.lo = N3.frac (319333686431) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319333686431 : Int) * 2199023255552 = (319333686431 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.lo) = q11EdgeS000G025082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082P08.l.hi = N3.frac (319333689875) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319333689875 : Int) * 2199023255552 = (319333689875 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082P08LogValue.hi) = q11EdgeS000G025082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082P08.a.lo = N3.frac (421129975183) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (421129975183 : Int) * 274877906944 = (421129975183 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G025082P08AtanValue.lo = q11EdgeS000G025082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082P08.a.hi = N3.frac (842259950367) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (842259950367 : Int) * 549755813888 = (842259950367 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G025082P08AtanValue.hi = q11EdgeS000G025082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082P08_exact : edge (q11EdgeS000G025082X - pinnedEdge 8) q11EdgeS000G025082Y = q11EdgeS000G025082P08 := by
  rw [q11EdgeS000G025082P08U_exact]
  exact q11EdgeS000G025082P08AtU_exact

end Li2Lean.P0.Q11Data
end
