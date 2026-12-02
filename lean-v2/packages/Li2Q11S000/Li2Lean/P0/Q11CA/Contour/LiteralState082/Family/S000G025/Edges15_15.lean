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
def q11EdgeS000G025082E2U : Rat := ((2027886421186607798249 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082E2LogArgument : Rat := ((4162486156169196914881031824025339487466001 : Rat) / 25019134805079167728249128057097050025000000)
def q11EdgeS000G025082E2AtanArgument : Rat := ((2027886421186607798249 : Rat) / 223970576050000000000)
theorem q11EdgeS000G025082E2U_exact : q11EdgeS000G025082X - 2 = q11EdgeS000G025082E2U := by
  have hBridge1 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031712650201017808249 : Int) * 1 - (2 : Int) * 5001913114507205005000) * (5001913114507205005000 : Int) = (2027886421186607798249 : Int) * 5001913114507205005000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082X - (2 : Rat)) = N3.frac (2027886421186607798249) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082E2U = N3.frac (2027886421186607798249) (5001913114507205005000) := rfl
  have hInt9 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2027886421186607798249 : Int) * 5001913114507205005000 = (2027886421186607798249 : Int) * 5001913114507205005000 := rfl
  have hBridge12 : (q11EdgeS000G025082X - (2 : Rat)) = q11EdgeS000G025082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G025082E2LogArgument_exact : q11EdgeS000G025082E2U ^ 2 + q11EdgeS000G025082Y ^ 2 = q11EdgeS000G025082E2LogArgument := by
  have hBridge1 : q11EdgeS000G025082E2U = N3.frac (2027886421186607798249) (5001913114507205005000) := rfl
  have hInt2 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2027886421186607798249 : Int) * (2027886421186607798249 : Int) * (25019134805079167728249128057097050025000000 : Int) = (4112323337233028081278531824025339487466001 : Int) * 5001913114507205005000 * 5001913114507205005000 := rfl
  have hBridge6 : (q11EdgeS000G025082E2U * q11EdgeS000G025082E2U) = N3.frac (4112323337233028081278531824025339487466001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2U ^ 2) = (q11EdgeS000G025082E2U * q11EdgeS000G025082E2U) := pow_two q11EdgeS000G025082E2U
  have hBridge8 : (q11EdgeS000G025082E2U ^ 2) = N3.frac (4112323337233028081278531824025339487466001) (25019134805079167728249128057097050025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4112323337233028081278531824025339487466001 : Int) * 1000765392203166709129965122283882001 + (2006512757446753344100000000000000 : Int) * 25019134805079167728249128057097050025000000) * (25019134805079167728249128057097050025000000 : Int) = (4162486156169196914881031824025339487466001 : Int) * 25019134805079167728249128057097050025000000 * 1000765392203166709129965122283882001 := rfl
  have hBridge21 : ((q11EdgeS000G025082E2U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = N3.frac (4162486156169196914881031824025339487466001) (25019134805079167728249128057097050025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G025082E2LogArgument = N3.frac (4162486156169196914881031824025339487466001) (25019134805079167728249128057097050025000000) := rfl
  have hInt23 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4162486156169196914881031824025339487466001 : Int) * 25019134805079167728249128057097050025000000 = (4162486156169196914881031824025339487466001 : Int) * 25019134805079167728249128057097050025000000 := rfl
  have hBridge26 : ((q11EdgeS000G025082E2U ^ 2) + (q11EdgeS000G025082Y ^ 2)) = q11EdgeS000G025082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G025082E2AtanArgument_exact : q11EdgeS000G025082E2U / q11EdgeS000G025082Y = q11EdgeS000G025082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G025082E2U = N3.frac (2027886421186607798249) (5001913114507205005000) := rfl
  have hBridge2 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := rfl
  have hInt3 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44794115210000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2027886421186607798249 : Int) * 1000382622901441001 * (223970576050000000000 : Int) = (2027886421186607798249 : Int) * 5001913114507205005000 * (44794115210000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G025082E2U / q11EdgeS000G025082Y) = N3.frac (2027886421186607798249) (223970576050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G025082E2AtanArgument = N3.frac (2027886421186607798249) (223970576050000000000) := rfl
  have hInt10 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2027886421186607798249 : Int) * 223970576050000000000 = (2027886421186607798249 : Int) * 223970576050000000000 := rfl
  have hBridge13 : (q11EdgeS000G025082E2U / q11EdgeS000G025082Y) = q11EdgeS000G025082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G025082E2LogK : Int := -3
def q11EdgeS000G025082E2LogDown : Rat := ((365856130903 : Rat) / 274877906944)
def q11EdgeS000G025082E2LogUp : Rat := ((1463424523613 : Rat) / 1099511627776)
def q11EdgeS000G025082E2LogY : Rat := ((90978223959 : Rat) / 640734037847)
theorem q11EdgeS000G025082E2LogK_exact : logRed q11EdgeS000G025082E2LogArgument = q11EdgeS000G025082E2LogK := by
  have hBridge1 : q11EdgeS000G025082E2LogArgument = N3.frac (4162486156169196914881031824025339487466001) (25019134805079167728249128057097050025000000) := rfl
  have hInt2 : (25019134805079167728249128057097050025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8026667189116136408064240481138461231465999 : Int) * 4162486156169196914881031824025339487466001 + (1335413527093296995596770394359605364765076 : Int) * 25019134805079167728249128057097050025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G025082E2LogArgument.num = (4162486156169196914881031824025339487466001 : Int) ∧ q11EdgeS000G025082E2LogArgument.den = (25019134805079167728249128057097050025000000 : Nat) := N3.canonical hInt2 (-8026667189116136408064240481138461231465999) (1335413527093296995596770394359605364765076) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4162486156169196914881031824025339487466001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4162486156169196914881031824025339487466001 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4162486156169196914881031824025339487466001 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25019134805079167728249128057097050025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25019134805079167728249128057097050025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25019134805079167728249128057097050025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3127391850634895966031141007137131253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4162486156169196914881031824025339487466001 : Int) * 8 * (3127391850634895966031141007137131253125000 : Int) = (4162486156169196914881031824025339487466001 : Int) * 25019134805079167728249128057097050025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G025082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4162486156169196914881031824025339487466001) (3127391850634895966031141007137131253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (3127391850634895966031141007137131253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127391850634895966031141007137131253124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (4162486156169196914881031824025339487466001 : Int) * 3 ≤ (4 : Int) * 3127391850634895966031141007137131253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22108934031993119481468556472506550101997 rfl
  have hBridge43 : (q11EdgeS000G025082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (3127391850634895966031141007137131253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3127391850634895966031141007137131253124999 rfl
  have hInt46 : (2 : Int) * 3127391850634895966031141007137131253125000 ≤ (4162486156169196914881031824025339487466001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6232674767237798812580813457801755956148003 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G025082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G025082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G025082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4162486156169196914881031824025339487466001 : Int) - (Nat.log2 25019134805079167728249128057097050025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G025082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G025082E2LogDown_exact : rdn (q11EdgeS000G025082E2LogArgument / pow2z q11EdgeS000G025082E2LogK) = q11EdgeS000G025082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G025082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G025082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G025082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G025082E2LogArgument = N3.frac (4162486156169196914881031824025339487466001) (25019134805079167728249128057097050025000000) := rfl
  have hInt11 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3127391850634895966031141007137131253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4162486156169196914881031824025339487466001 : Int) * 8 * (3127391850634895966031141007137131253125000 : Int) = (4162486156169196914881031824025339487466001 : Int) * 25019134805079167728249128057097050025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082E2LogArgument / pow2z q11EdgeS000G025082E2LogK) = N3.frac (4162486156169196914881031824025339487466001) (3127391850634895966031141007137131253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (3127391850634895966031141007137131253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1463424523612 : Int) * 3127391850634895966031141007137131253125000 ≤ (4162486156169196914881031824025339487466001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1235355519217555494105208473982597679743776 rfl
  have hInt19 : (4162486156169196914881031824025339487466001 : Int) * 1099511627776 < ((1463424523612 : Int)+1) * 3127391850634895966031141007137131253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892036331417340471925932533154533573381223 rfl
  have hBridge20 : (rdn (q11EdgeS000G025082E2LogArgument / pow2z q11EdgeS000G025082E2LogK)) = N3.frac (1463424523612) 1099511627776 := root129_rdn_cert (1463424523612 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G025082E2LogDown = N3.frac (365856130903) (274877906944) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1463424523612 : Int) * 274877906944 = (365856130903 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G025082E2LogArgument / pow2z q11EdgeS000G025082E2LogK)) = q11EdgeS000G025082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G025082E2LogUp_exact : rup (q11EdgeS000G025082E2LogArgument / pow2z q11EdgeS000G025082E2LogK) = q11EdgeS000G025082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G025082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G025082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G025082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G025082E2LogArgument = N3.frac (4162486156169196914881031824025339487466001) (25019134805079167728249128057097050025000000) := rfl
  have hInt18 : (25019134805079167728249128057097050025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3127391850634895966031141007137131253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4162486156169196914881031824025339487466001 : Int) * 8 * (3127391850634895966031141007137131253125000 : Int) = (4162486156169196914881031824025339487466001 : Int) * 25019134805079167728249128057097050025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G025082E2LogArgument / pow2z q11EdgeS000G025082E2LogK) = N3.frac (4162486156169196914881031824025339487466001) (3127391850634895966031141007137131253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (3127391850634895966031141007137131253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1463424523613 : Int)-1) * 3127391850634895966031141007137131253125000 < (4162486156169196914881031824025339487466001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1235355519217555494105208473982597679743775 rfl
  have hInt26 : (4162486156169196914881031824025339487466001 : Int) * 1099511627776 ≤ (1463424523613 : Int) * 3127391850634895966031141007137131253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1892036331417340471925932533154533573381224 rfl
  have hBridge27 : (rup (q11EdgeS000G025082E2LogArgument / pow2z q11EdgeS000G025082E2LogK)) = N3.frac (1463424523613) 1099511627776 := root129_rup_cert (1463424523613 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G025082E2LogUp = N3.frac (1463424523613) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1463424523613 : Int) * 1099511627776 = (1463424523613 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G025082E2LogArgument / pow2z q11EdgeS000G025082E2LogK)) = q11EdgeS000G025082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G025082E2LogY_exact : logCoordinate q11EdgeS000G025082E2LogDown = q11EdgeS000G025082E2LogY := by
  have hBridge1 : q11EdgeS000G025082E2LogDown = N3.frac (365856130903) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((365856130903 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (90978223959 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G025082E2LogDown - (1 : Rat)) = N3.frac (90978223959) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((365856130903 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (640734037847 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G025082E2LogDown + (1 : Rat)) = N3.frac (640734037847) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90978223959 : Int) * 274877906944 * (640734037847 : Int) = (90978223959 : Int) * 274877906944 * (640734037847 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G025082E2LogDown - (1 : Rat)) / (q11EdgeS000G025082E2LogDown + (1 : Rat))) = N3.frac (90978223959) (640734037847) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G025082E2LogDown = ((q11EdgeS000G025082E2LogDown - (1 : Rat)) / (q11EdgeS000G025082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G025082E2LogDown = N3.frac (90978223959) (640734037847) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt23 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90978223959 : Int) * 640734037847 = (90978223959 : Int) * 640734037847 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G025082E2LogDown = q11EdgeS000G025082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G025082E2LogH0 : Rat := ((645780783839536033970354204150784394158653632421953647209403645823726374442897354250642738481617988103640171421142007764 : Rat) / 641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695)
def q11EdgeS000G025082E2LogH1 : Rat := ((1581550431201511728894002699056691549201174075487758567090887027422551145512000263141576616076247 : Rat) / 4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565)
def q11EdgeS000G025082E2LogH2 : Rat := ((772266815219248713225898917715887690475378773962012931124932485873872544 : Rat) / 3805655428141077990130794793254143722202731559246425880732123308647161095)
def q11EdgeS000G025082E2LogH3 : Rat := ((1883526796523762608336409643283104201310318444055 : Rat) / 12977824834246484640778568711782536779351225350637)
def q11EdgeS000G025082E2LogH4 : Rat := ((4590434514925534767052628 : Rat) / 40643470618316362011145491)
def q11EdgeS000G025082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082E2LogP1 : Rat := ((8277037234733961633681 : Rat) / 410540107255720828395409)
def q11EdgeS000G025082E2LogP2 : Rat := ((68509345385172426297148910636423682433609761 : Rat) / 168543179665538761568552840412760217913652277281)
def q11EdgeS000G025082E2LogP3 : Rat := ((567054402680321475032939313579147436105618728205091236005587960241 : Rat) / 69193735057110508911468996240984431312776937440844106922402241975402929)
def q11EdgeS000G025082E2LogP4 : Rat := ((4693530405104846423714692449962448926503723969460508635002051255377185481537428834477121 : Rat) / 28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961)
def q11EdgeS000G025082E2LogP5 : Rat := ((38848525925408788766800448824438117677711568096083106808646006977092719822992254019477319369024417466577512401 : Rat) / 11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049)
def q11EdgeS000G025082E2LogP6 : Rat := ((321550695599136178847959974918822127901800897851428072974875348725240064581761072797894941541868601743837766241122321051654996778081 : Rat) / 4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041)
theorem q11EdgeS000G025082E2LogH6_exact : hsum (q11EdgeS000G025082E2LogY ^ 2) 6 0 = q11EdgeS000G025082E2LogH6 := by
  have hBridge1 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt2 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge6 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge8 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G025082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G025082E2LogH5_exact : hsum (q11EdgeS000G025082E2LogY ^ 2) 5 1 = q11EdgeS000G025082E2LogH5 := by
  have hBridge1 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt2 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge6 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge8 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8277037234733961633681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 410540107255720828395409 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH6)) = q11EdgeS000G025082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 5 0 q11EdgeS000G025082E2LogH6 q11EdgeS000G025082E2LogH5 q11EdgeS000G025082E2LogH6_exact hBridge32
theorem q11EdgeS000G025082E2LogH4_exact : hsum (q11EdgeS000G025082E2LogY ^ 2) 4 2 = q11EdgeS000G025082E2LogH4 := by
  have hBridge1 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt2 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge6 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge8 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E2LogH4 = N3.frac (4590434514925534767052628) (40643470618316362011145491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4515941179812929112349499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8277037234733961633681 : Int) * (1 : Int) * (4515941179812929112349499 : Int) = (8277037234733961633681 : Int) * 410540107255720828395409 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH5) = N3.frac (8277037234733961633681) (4515941179812929112349499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4515941179812929112349499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40643470618316362011145491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4515941179812929112349499 + (8277037234733961633681 : Int) * 9) * (40643470618316362011145491 : Int) = (4590434514925534767052628 : Int) * 9 * 4515941179812929112349499 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH5)) = N3.frac (4590434514925534767052628) (40643470618316362011145491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40643470618316362011145491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40643470618316362011145491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4590434514925534767052628 : Int) * 40643470618316362011145491 = (4590434514925534767052628 : Int) * 40643470618316362011145491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH5)) = q11EdgeS000G025082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 4 1 q11EdgeS000G025082E2LogH5 q11EdgeS000G025082E2LogH4 q11EdgeS000G025082E2LogH5_exact hBridge32
theorem q11EdgeS000G025082E2LogH3_exact : hsum (q11EdgeS000G025082E2LogY ^ 2) 3 3 = q11EdgeS000G025082E2LogH3 := by
  have hBridge1 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt2 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge6 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge8 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E2LogH3 = N3.frac (1883526796523762608336409643283104201310318444055) (12977824834246484640778568711782536779351225350637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E2LogH4 = N3.frac (4590434514925534767052628) (40643470618316362011145491) := rfl
  have hInt19 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40643470618316362011145491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1853974976320926377254081244540362397050175050091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8277037234733961633681 : Int) * (4590434514925534767052628 : Int) * (1853974976320926377254081244540362397050175050091 : Int) = (4221688600405175868904056963248829180020484852 : Int) * 410540107255720828395409 * 40643470618316362011145491 := rfl
  have hBridge23 : ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH4) = N3.frac (4221688600405175868904056963248829180020484852) (1853974976320926377254081244540362397050175050091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1853974976320926377254081244540362397050175050091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12977824834246484640778568711782536779351225350637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1853974976320926377254081244540362397050175050091 + (4221688600405175868904056963248829180020484852 : Int) * 7) * (12977824834246484640778568711782536779351225350637 : Int) = (1883526796523762608336409643283104201310318444055 : Int) * 7 * 1853974976320926377254081244540362397050175050091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH4)) = N3.frac (1883526796523762608336409643283104201310318444055) (12977824834246484640778568711782536779351225350637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12977824834246484640778568711782536779351225350637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12977824834246484640778568711782536779351225350637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1883526796523762608336409643283104201310318444055 : Int) * 12977824834246484640778568711782536779351225350637 = (1883526796523762608336409643283104201310318444055 : Int) * 12977824834246484640778568711782536779351225350637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH4)) = q11EdgeS000G025082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 3 2 q11EdgeS000G025082E2LogH4 q11EdgeS000G025082E2LogH3 q11EdgeS000G025082E2LogH4_exact hBridge32
theorem q11EdgeS000G025082E2LogH2_exact : hsum (q11EdgeS000G025082E2LogY ^ 2) 2 4 = q11EdgeS000G025082E2LogH2 := by
  have hBridge1 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt2 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge6 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge8 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E2LogH2 = N3.frac (772266815219248713225898917715887690475378773962012931124932485873872544) (3805655428141077990130794793254143722202731559246425880732123308647161095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E2LogH3 = N3.frac (1883526796523762608336409643283104201310318444055) (12977824834246484640778568711782536779351225350637) := rfl
  have hInt19 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12977824834246484640778568711782536779351225350637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (761131085628215598026158958650828744440546311849285176146424661729432219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8277037234733961633681 : Int) * (1883526796523762608336409643283104201310318444055 : Int) * (761131085628215598026158958650828744440546311849285176146424661729432219 : Int) = (2227145918206623039947991813011789206966492422545550995701564828888065 : Int) * 410540107255720828395409 * 12977824834246484640778568711782536779351225350637 := rfl
  have hBridge23 : ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH3) = N3.frac (2227145918206623039947991813011789206966492422545550995701564828888065) (761131085628215598026158958650828744440546311849285176146424661729432219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761131085628215598026158958650828744440546311849285176146424661729432219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3805655428141077990130794793254143722202731559246425880732123308647161095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 761131085628215598026158958650828744440546311849285176146424661729432219 + (2227145918206623039947991813011789206966492422545550995701564828888065 : Int) * 5) * (3805655428141077990130794793254143722202731559246425880732123308647161095 : Int) = (772266815219248713225898917715887690475378773962012931124932485873872544 : Int) * 5 * 761131085628215598026158958650828744440546311849285176146424661729432219 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH3)) = N3.frac (772266815219248713225898917715887690475378773962012931124932485873872544) (3805655428141077990130794793254143722202731559246425880732123308647161095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3805655428141077990130794793254143722202731559246425880732123308647161095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3805655428141077990130794793254143722202731559246425880732123308647161095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (772266815219248713225898917715887690475378773962012931124932485873872544 : Int) * 3805655428141077990130794793254143722202731559246425880732123308647161095 = (772266815219248713225898917715887690475378773962012931124932485873872544 : Int) * 3805655428141077990130794793254143722202731559246425880732123308647161095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH3)) = q11EdgeS000G025082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 2 3 q11EdgeS000G025082E2LogH3 q11EdgeS000G025082E2LogH2 q11EdgeS000G025082E2LogH3_exact hBridge32
theorem q11EdgeS000G025082E2LogH1_exact : hsum (q11EdgeS000G025082E2LogY ^ 2) 1 5 = q11EdgeS000G025082E2LogH1 := by
  have hBridge1 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt2 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge6 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge8 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E2LogH1 = N3.frac (1581550431201511728894002699056691549201174075487758567090887027422551145512000263141576616076247) (4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E2LogH2 = N3.frac (772266815219248713225898917715887690475378773962012931124932485873872544) (3805655428141077990130794793254143722202731559246425880732123308647161095) := rfl
  have hInt19 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3805655428141077990130794793254143722202731559246425880732123308647161095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1562374187647354327835362810052257221735153575503816733688022106840717370947296905411651981412855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8277037234733961633681 : Int) * (772266815219248713225898917715887690475378773962012931124932485873872544 : Int) * (1562374187647354327835362810052257221735153575503816733688022106840717370947296905411651981412855 : Int) = (6392081184719133686213296334811442488673499994647277800954973527277924854901119243308211554464 : Int) * 410540107255720828395409 * 3805655428141077990130794793254143722202731559246425880732123308647161095 := rfl
  have hBridge23 : ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH2) = N3.frac (6392081184719133686213296334811442488673499994647277800954973527277924854901119243308211554464) (1562374187647354327835362810052257221735153575503816733688022106840717370947296905411651981412855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1562374187647354327835362810052257221735153575503816733688022106840717370947296905411651981412855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1562374187647354327835362810052257221735153575503816733688022106840717370947296905411651981412855 + (6392081184719133686213296334811442488673499994647277800954973527277924854901119243308211554464 : Int) * 3) * (4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565 : Int) = (1581550431201511728894002699056691549201174075487758567090887027422551145512000263141576616076247 : Int) * 3 * 1562374187647354327835362810052257221735153575503816733688022106840717370947296905411651981412855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH2)) = N3.frac (1581550431201511728894002699056691549201174075487758567090887027422551145512000263141576616076247) (4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1581550431201511728894002699056691549201174075487758567090887027422551145512000263141576616076247 : Int) * 4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565 = (1581550431201511728894002699056691549201174075487758567090887027422551145512000263141576616076247 : Int) * 4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH2)) = q11EdgeS000G025082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 1 4 q11EdgeS000G025082E2LogH2 q11EdgeS000G025082E2LogH1 q11EdgeS000G025082E2LogH2_exact hBridge32
theorem q11EdgeS000G025082E2LogH0_exact : hsum (q11EdgeS000G025082E2LogY ^ 2) 0 6 = q11EdgeS000G025082E2LogH0 := by
  have hBridge1 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt2 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge6 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge8 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G025082E2LogH0 = N3.frac (645780783839536033970354204150784394158653632421953647209403645823726374442897354250642738481617988103640171421142007764) (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G025082E2LogH1 = N3.frac (1581550431201511728894002699056691549201174075487758567090887027422551145512000263141576616076247) (4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565) := rfl
  have hInt19 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8277037234733961633681 : Int) * (1581550431201511728894002699056691549201174075487758567090887027422551145512000263141576616076247 : Int) * (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 : Int) = (4363517269221488425125641841214885873958044502138101628660673027627655322975547885767131043017437621503382658726425069 : Int) * 410540107255720828395409 * 4687122562942062983506088430156771665205460726511450201064066320522152112841890716234955944238565 := rfl
  have hBridge23 : ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH1) = N3.frac (4363517269221488425125641841214885873958044502138101628660673027627655322975547885767131043017437621503382658726425069) (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 + (4363517269221488425125641841214885873958044502138101628660673027627655322975547885767131043017437621503382658726425069 : Int) * 1) * (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 : Int) = (645780783839536033970354204150784394158653632421953647209403645823726374442897354250642738481617988103640171421142007764 : Int) * 1 * 641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH1)) = N3.frac (645780783839536033970354204150784394158653632421953647209403645823726374442897354250642738481617988103640171421142007764) (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (645780783839536033970354204150784394158653632421953647209403645823726374442897354250642738481617988103640171421142007764 : Int) * 641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 = (645780783839536033970354204150784394158653632421953647209403645823726374442897354250642738481617988103640171421142007764 : Int) * 641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G025082E2LogY ^ 2) * q11EdgeS000G025082E2LogH1)) = q11EdgeS000G025082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 0 5 q11EdgeS000G025082E2LogH1 q11EdgeS000G025082E2LogH0 q11EdgeS000G025082E2LogH1_exact hBridge32
theorem q11EdgeS000G025082E2LogP0_exact : (q11EdgeS000G025082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G025082E2LogP0 := by
  have hBridge1 : q11EdgeS000G025082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G025082E2LogP1_exact : (q11EdgeS000G025082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G025082E2LogP1 := by
  have hBridge1 : q11EdgeS000G025082E2LogP1 = N3.frac (8277037234733961633681) (410540107255720828395409) := rfl
  have hBridge2 : q11EdgeS000G025082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt4 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge8 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge10 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8277037234733961633681 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 1 * 410540107255720828395409 := rfl
  have hBridge15 : (q11EdgeS000G025082E2LogP0 * (q11EdgeS000G025082E2LogY ^ 2)) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8277037234733961633681 : Int) * 410540107255720828395409 = (8277037234733961633681 : Int) * 410540107255720828395409 := rfl
  have hBridge19 : (q11EdgeS000G025082E2LogP0 * (q11EdgeS000G025082E2LogY ^ 2)) = q11EdgeS000G025082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 0 q11EdgeS000G025082E2LogP0 q11EdgeS000G025082E2LogP1 q11EdgeS000G025082E2LogP0_exact hBridge19
theorem q11EdgeS000G025082E2LogP2_exact : (q11EdgeS000G025082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G025082E2LogP2 := by
  have hBridge1 : q11EdgeS000G025082E2LogP2 = N3.frac (68509345385172426297148910636423682433609761) (168543179665538761568552840412760217913652277281) := rfl
  have hBridge2 : q11EdgeS000G025082E2LogP1 = N3.frac (8277037234733961633681) (410540107255720828395409) := rfl
  have hBridge3 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt4 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge8 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge10 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge9.trans hBridge8
  have hInt11 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168543179665538761568552840412760217913652277281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8277037234733961633681 : Int) * (8277037234733961633681 : Int) * (168543179665538761568552840412760217913652277281 : Int) = (68509345385172426297148910636423682433609761 : Int) * 410540107255720828395409 * 410540107255720828395409 := rfl
  have hBridge15 : (q11EdgeS000G025082E2LogP1 * (q11EdgeS000G025082E2LogY ^ 2)) = N3.frac (68509345385172426297148910636423682433609761) (168543179665538761568552840412760217913652277281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168543179665538761568552840412760217913652277281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168543179665538761568552840412760217913652277281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68509345385172426297148910636423682433609761 : Int) * 168543179665538761568552840412760217913652277281 = (68509345385172426297148910636423682433609761 : Int) * 168543179665538761568552840412760217913652277281 := rfl
  have hBridge19 : (q11EdgeS000G025082E2LogP1 * (q11EdgeS000G025082E2LogY ^ 2)) = q11EdgeS000G025082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 1 q11EdgeS000G025082E2LogP1 q11EdgeS000G025082E2LogP2 q11EdgeS000G025082E2LogP1_exact hBridge19
theorem q11EdgeS000G025082E2LogP3_exact : (q11EdgeS000G025082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G025082E2LogP3 := by
  have hBridge1 : q11EdgeS000G025082E2LogP3 = N3.frac (567054402680321475032939313579147436105618728205091236005587960241) (69193735057110508911468996240984431312776937440844106922402241975402929) := rfl
  have hBridge2 : q11EdgeS000G025082E2LogP2 = N3.frac (68509345385172426297148910636423682433609761) (168543179665538761568552840412760217913652277281) := rfl
  have hBridge3 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt4 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge8 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge10 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge9.trans hBridge8
  have hInt11 : (168543179665538761568552840412760217913652277281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69193735057110508911468996240984431312776937440844106922402241975402929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68509345385172426297148910636423682433609761 : Int) * (8277037234733961633681 : Int) * (69193735057110508911468996240984431312776937440844106922402241975402929 : Int) = (567054402680321475032939313579147436105618728205091236005587960241 : Int) * 168543179665538761568552840412760217913652277281 * 410540107255720828395409 := rfl
  have hBridge15 : (q11EdgeS000G025082E2LogP2 * (q11EdgeS000G025082E2LogY ^ 2)) = N3.frac (567054402680321475032939313579147436105618728205091236005587960241) (69193735057110508911468996240984431312776937440844106922402241975402929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69193735057110508911468996240984431312776937440844106922402241975402929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69193735057110508911468996240984431312776937440844106922402241975402929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (567054402680321475032939313579147436105618728205091236005587960241 : Int) * 69193735057110508911468996240984431312776937440844106922402241975402929 = (567054402680321475032939313579147436105618728205091236005587960241 : Int) * 69193735057110508911468996240984431312776937440844106922402241975402929 := rfl
  have hBridge19 : (q11EdgeS000G025082E2LogP2 * (q11EdgeS000G025082E2LogY ^ 2)) = q11EdgeS000G025082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 2 q11EdgeS000G025082E2LogP2 q11EdgeS000G025082E2LogP3 q11EdgeS000G025082E2LogP2_exact hBridge19
theorem q11EdgeS000G025082E2LogP4_exact : (q11EdgeS000G025082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G025082E2LogP4 := by
  have hBridge1 : q11EdgeS000G025082E2LogP4 = N3.frac (4693530405104846423714692449962448926503723969460508635002051255377185481537428834477121) (28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961) := rfl
  have hBridge2 : q11EdgeS000G025082E2LogP3 = N3.frac (567054402680321475032939313579147436105618728205091236005587960241) (69193735057110508911468996240984431312776937440844106922402241975402929) := rfl
  have hBridge3 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt4 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge8 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge10 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge9.trans hBridge8
  have hInt11 : (69193735057110508911468996240984431312776937440844106922402241975402929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (567054402680321475032939313579147436105618728205091236005587960241 : Int) * (8277037234733961633681 : Int) * (28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961 : Int) = (4693530405104846423714692449962448926503723969460508635002051255377185481537428834477121 : Int) * 69193735057110508911468996240984431312776937440844106922402241975402929 * 410540107255720828395409 := rfl
  have hBridge15 : (q11EdgeS000G025082E2LogP3 * (q11EdgeS000G025082E2LogY ^ 2)) = N3.frac (4693530405104846423714692449962448926503723969460508635002051255377185481537428834477121) (28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4693530405104846423714692449962448926503723969460508635002051255377185481537428834477121 : Int) * 28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961 = (4693530405104846423714692449962448926503723969460508635002051255377185481537428834477121 : Int) * 28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961 := rfl
  have hBridge19 : (q11EdgeS000G025082E2LogP3 * (q11EdgeS000G025082E2LogY ^ 2)) = q11EdgeS000G025082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 3 q11EdgeS000G025082E2LogP3 q11EdgeS000G025082E2LogP4 q11EdgeS000G025082E2LogP3_exact hBridge19
theorem q11EdgeS000G025082E2LogP5_exact : (q11EdgeS000G025082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G025082E2LogP5 := by
  have hBridge1 : q11EdgeS000G025082E2LogP5 = N3.frac (38848525925408788766800448824438117677711568096083106808646006977092719822992254019477319369024417466577512401) (11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049) := rfl
  have hBridge2 : q11EdgeS000G025082E2LogP4 = N3.frac (4693530405104846423714692449962448926503723969460508635002051255377185481537428834477121) (28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961) := rfl
  have hBridge3 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt4 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge8 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge10 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge9.trans hBridge8
  have hInt11 : (28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4693530405104846423714692449962448926503723969460508635002051255377185481537428834477121 : Int) * (8277037234733961633681 : Int) * (11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049 : Int) = (38848525925408788766800448824438117677711568096083106808646006977092719822992254019477319369024417466577512401 : Int) * 28406803411770078687915687455495585849730065009160304248873129215285770380859943734757308752961 * 410540107255720828395409 := rfl
  have hBridge15 : (q11EdgeS000G025082E2LogP4 * (q11EdgeS000G025082E2LogY ^ 2)) = N3.frac (38848525925408788766800448824438117677711568096083106808646006977092719822992254019477319369024417466577512401) (11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38848525925408788766800448824438117677711568096083106808646006977092719822992254019477319369024417466577512401 : Int) * 11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049 = (38848525925408788766800448824438117677711568096083106808646006977092719822992254019477319369024417466577512401 : Int) * 11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049 := rfl
  have hBridge19 : (q11EdgeS000G025082E2LogP4 * (q11EdgeS000G025082E2LogY ^ 2)) = q11EdgeS000G025082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 4 q11EdgeS000G025082E2LogP4 q11EdgeS000G025082E2LogP5 q11EdgeS000G025082E2LogP4_exact hBridge19
theorem q11EdgeS000G025082E2LogP6_exact : (q11EdgeS000G025082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G025082E2LogP6 := by
  have hBridge1 : q11EdgeS000G025082E2LogP6 = N3.frac (321550695599136178847959974918822127901800897851428072974875348725240064581761072797894941541868601743837766241122321051654996778081) (4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041) := rfl
  have hBridge2 : q11EdgeS000G025082E2LogP5 = N3.frac (38848525925408788766800448824438117677711568096083106808646006977092719822992254019477319369024417466577512401) (11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049) := rfl
  have hBridge3 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hInt4 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge8 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge10 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge9.trans hBridge8
  have hInt11 : (11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38848525925408788766800448824438117677711568096083106808646006977092719822992254019477319369024417466577512401 : Int) * (8277037234733961633681 : Int) * (4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041 : Int) = (321550695599136178847959974918822127901800897851428072974875348725240064581761072797894941541868601743837766241122321051654996778081 : Int) * 11662132119460264464458701132901263786994465234905737192377144959929067620362214661179556498883646372402487068407556049 * 410540107255720828395409 := rfl
  have hBridge15 : (q11EdgeS000G025082E2LogP5 * (q11EdgeS000G025082E2LogY ^ 2)) = N3.frac (321550695599136178847959974918822127901800897851428072974875348725240064581761072797894941541868601743837766241122321051654996778081) (4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (321550695599136178847959974918822127901800897851428072974875348725240064581761072797894941541868601743837766241122321051654996778081 : Int) * 4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041 = (321550695599136178847959974918822127901800897851428072974875348725240064581761072797894941541868601743837766241122321051654996778081 : Int) * 4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041 := rfl
  have hBridge19 : (q11EdgeS000G025082E2LogP5 * (q11EdgeS000G025082E2LogY ^ 2)) = q11EdgeS000G025082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2LogY ^ 2) 5 q11EdgeS000G025082E2LogP5 q11EdgeS000G025082E2LogP6 q11EdgeS000G025082E2LogP5_exact hBridge19
def q11EdgeS000G025082E2LogPositive : QI := ⟨((-986002662455 : Rat) / 549755813888), ((-986002662433 : Rat) / 549755813888)⟩
theorem q11EdgeS000G025082E2LogPositive_exact : logPos q11EdgeS000G025082E2LogArgument q11EdgeS000G025082E2LogK = q11EdgeS000G025082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G025082E2LogArgument q11EdgeS000G025082E2LogK q11EdgeS000G025082E2LogDown q11EdgeS000G025082E2LogUp q11EdgeS000G025082E2LogY q11EdgeS000G025082E2LogH0 q11EdgeS000G025082E2LogP6 q11EdgeS000G025082E2LogPositive
    q11EdgeS000G025082E2LogDown_exact q11EdgeS000G025082E2LogUp_exact q11EdgeS000G025082E2LogY_exact q11EdgeS000G025082E2LogH0_exact q11EdgeS000G025082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E2LogDown = N3.frac (365856130903) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G025082E2LogUp = N3.frac (1463424523613) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G025082E2LogY = N3.frac (90978223959) (640734037847) := rfl
  have hBridge7 : q11EdgeS000G025082E2LogH0 = N3.frac (645780783839536033970354204150784394158653632421953647209403645823726374442897354250642738481617988103640171421142007764) (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695) := rfl
  have hBridge8 : q11EdgeS000G025082E2LogP6 = N3.frac (321550695599136178847959974918822127901800897851428072974875348725240064581761072797894941541868601743837766241122321051654996778081) (4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (365856130903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365856130902 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G025082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (640734037847 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640734037846 rfl
  have hInt15 : (0 : Int) * 640734037847 ≤ (90978223959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90978223959 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G025082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90978223959 : Int) * (645780783839536033970354204150784394158653632421953647209403645823726374442897354250642738481617988103640171421142007764 : Int) * (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 : Int) = (58751988780571877217205516751787270017288121548393362504134000260582093130001009351863535681277708926375973218701808889896108817676 : Int) * 640734037847 * 641417266570314545545228562309569508284695587919815545580742972796098719119921806364875607438600550482136788762415582695 := rfl
  have hBridge21 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0) = N3.frac (58751988780571877217205516751787270017288121548393362504134000260582093130001009351863535681277708926375973218701808889896108817676) (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (58751988780571877217205516751787270017288121548393362504134000260582093130001009351863535681277708926375973218701808889896108817676 : Int) * (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 : Int) = (117503977561143754434411033503574540034576243096786725008268000521164186260002018703727071362555417852751946437403617779792217635352 : Int) * 1 * 410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) = N3.frac (117503977561143754434411033503574540034576243096786725008268000521164186260002018703727071362555417852751946437403617779792217635352) (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3067689108101976843307068388291635079689562978025089953249678230884610342184499231044840374309148275856468042319801954582487729515294451742850582725364727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90978223959 : Int) * (321550695599136178847959974918822127901800897851428072974875348725240064581761072797894941541868601743837766241122321051654996778081 : Int) * (3067689108101976843307068388291635079689562978025089953249678230884610342184499231044840374309148275856468042319801954582487729515294451742850582725364727 : Int) = (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679 : Int) * 640734037847 * 4787772971153603841932258601356325392685132740061977575911396797057711568203481490365231763034616143805933269807198450822725126538651901779041 := rfl
  have hBridge31 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) = N3.frac (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679) (3067689108101976843307068388291635079689562978025089953249678230884610342184499231044840374309148275856468042319801954582487729515294451742850582725364727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (640734037847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90978223959 : Int) * (90978223959 : Int) * (410540107255720828395409 : Int) = (8277037234733961633681 : Int) * 640734037847 * 640734037847 := rfl
  have hBridge36 : (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) = N3.frac (8277037234733961633681) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G025082E2LogY ^ 2) = (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogY) := pow_two q11EdgeS000G025082E2LogY
  have hBridge38 : (q11EdgeS000G025082E2LogY ^ 2) = N3.frac (8277037234733961633681) (410540107255720828395409) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 410540107255720828395409 - (8277037234733961633681 : Int) * 1) * (410540107255720828395409 : Int) = (402263070020986866761728 : Int) * 1 * 410540107255720828395409 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2)) = N3.frac (402263070020986866761728) (410540107255720828395409) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3067689108101976843307068388291635079689562978025089953249678230884610342184499231044840374309148275856468042319801954582487729515294451742850582725364727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (410540107255720828395409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3005840395823710019618929608100214095495263660627078656558548408081680992938071267722679185053165663652083129429241611879621820952300507891029145691357184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (402263070020986866761728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679 : Int) * 410540107255720828395409 * (3005840395823710019618929608100214095495263660627078656558548408081680992938071267722679185053165663652083129429241611879621820952300507891029145691357184 : Int) = (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679 : Int) * 3067689108101976843307068388291635079689562978025089953249678230884610342184499231044840374309148275856468042319801954582487729515294451742850582725364727 * (402263070020986866761728 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))) = N3.frac (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679) (3005840395823710019618929608100214095495263660627078656558548408081680992938071267722679185053165663652083129429241611879621820952300507891029145691357184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3005840395823710019618929608100214095495263660627078656558548408081680992938071267722679185053165663652083129429241611879621820952300507891029145691357184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679 : Int) * (1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592 : Int) = (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679 : Int) * 1 * 3005840395823710019618929608100214095495263660627078656558548408081680992938071267722679185053165663652083129429241611879621820952300507891029145691357184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2)))) = N3.frac (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679) (1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G025082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G025082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G025082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G025082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1463424523613 : Int) * 274877906944 - (365856130903 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G025082E2LogUp - q11EdgeS000G025082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1463424523612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365856130903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1463424523612 : Int) = (1 : Int) * 1099511627776 * (365856130903 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G025082E2LogUp - q11EdgeS000G025082E2LogDown) / q11EdgeS000G025082E2LogDown) = N3.frac (1) (1463424523612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((117503977561143754434411033503574540034576243096786725008268000521164186260002018703727071362555417852751946437403617779792217635352 : Int) * 1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592 - (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679 : Int) * 410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665) * (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) = (23633755375102443729669073706744470221047517177433500508164023118970976445458078979655114942947104060051690861281876375745310212509242618334495605673356783 : Int) * 410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 * 1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) = N3.frac (23633755375102443729669073706744470221047517177433500508164023118970976445458078979655114942947104060051690861281876375745310212509242618334495605673356783) (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G025082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23633755375102443729669073706744470221047517177433500508164023118970976445458078979655114942947104060051690861281876375745310212509242618334495605673356783 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560) * (7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 : Int) = (-14138617778789054051270766127622678561356815328115878396103765856596952681797716930871993143441134160200392657614668144753533921264420557598981894224616878797331466070849 : Int) * 82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) + ((q11EdgeS000G025082E2LogK : Rat) * L2.hi)) = N3.frac (-14138617778789054051270766127622678561356815328115878396103765856596952681797716930871993143441134160200392657614668144753533921264420557598981894224616878797331466070849) (7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((117503977561143754434411033503574540034576243096786725008268000521164186260002018703727071362555417852751946437403617779792217635352 : Int) * 1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592 + (29254111198390446966169181208432622396734984844154505131088004856433115751559082547634988735349334424801050245247116120151368704477676640242679 : Int) * 410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665) * (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) = (23633755378320395961492022873023080153975105641074348841021018683390656979665721712326614023186952820940117648009991902722492985725893175827040036100051473 : Int) * 410977875154383207912071082893125107051563322881089009783390721525914808110532201211072812948011399841336467308328630253640688257665 * 1502920197911855009809464804050107047747631830313539328279274204040840496469035633861339592526582831826041564714620805939810910476150253945514572845678592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) = N3.frac (23633755378320395961492022873023080153975105641074348841021018683390656979665721712326614023186952820940117648009991902722492985725893175827040036100051473) (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1463424523612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((23633755378320395961492022873023080153975105641074348841021018683390656979665721712326614023186952820940117648009991902722492985725893175827040036100051473 : Int) * 1463424523612 + (1 : Int) * 82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560) * (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) = (23633755378376880330553387571552165393804010517811083671659334388794966969839918426480753266622359199330083545947710933635179213417408789939091312782414353 : Int) * 82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 * 1463424523612 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) + ((q11EdgeS000G025082E2LogUp - q11EdgeS000G025082E2LogDown) / q11EdgeS000G025082E2LogDown)) = N3.frac (23633755378376880330553387571552165393804010517811083671659334388794966969839918426480753266622359199330083545947710933635179213417408789939091312782414353) (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G025082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((23633755378376880330553387571552165393804010517811083671659334388794966969839918426480753266622359199330083545947710933635179213417408789939091312782414353 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560) * (7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 : Int) = (-14138617778476779442550721448222887678352144704999780867038283667244371227182322368103783971612611857681022224052129928626027106394913854738658512100896484481515549578431 : Int) * 82660610885152025539520564222755887626119750667244663055360081222246227305796959862373677588962055750432286059304144326689600076188263967003301506512322560 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) + ((q11EdgeS000G025082E2LogUp - q11EdgeS000G025082E2LogDown) / q11EdgeS000G025082E2LogDown)) + ((q11EdgeS000G025082E2LogK : Rat) * L2.lo)) = N3.frac (-14138617778476779442550721448222887678352144704999780867038283667244371227182322368103783971612611857681022224052129928626027106394913854738658512100896484481515549578431) (7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1972005324910 : Int) * 7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 ≤ (-14138617778789054051270766127622678561356815328115878396103765856596952681797716930871993143441134160200392657614668144753533921264420557598981894224616878797331466070849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 703184580161706511513410718025578490995655746701216755922927680985605733686605594406322808528204915661981535059951390985648603102268705236744088541578535416301067698176 rfl
  have hInt114 : (-14138617778789054051270766127622678561356815328115878396103765856596952681797716930871993143441134160200392657614668144753533921264420557598981894224616878797331466070849 : Int) * 1099511627776 < ((-1972005324910 : Int)+1) * 7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7179945577800332056937570824824523707235063883277407879330986314971409046910791243054545796986517503164339690993681757845680749866735350454336148514421464583698932301823 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) + ((q11EdgeS000G025082E2LogK : Rat) * L2.hi))) = N3.frac (-1972005324910) 1099511627776 := root129_rdn_cert (-1972005324910 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1972005324866 : Int)-1) * 7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 < (-14138617778476779442550721448222887678352144704999780867038283667244371227182322368103783971612611857681022224052129928626027106394913854738658512100896484481515549578431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5078151134683857394433332821940954600183319269180151549397716606636313905772012685220411959187632083203425523316039176942882313532011355125764470404914699564100609900543 rfl
  have hInt118 : (-14138617778476779442550721448222887678352144704999780867038283667244371227182322368103783971612611857681022224052129928626027106394913854738658512100896484481515549578431 : Int) * 1099511627776 ≤ (-1972005324866 : Int) * 7883130157962038568450981542850102198230719629978624635253913995957014780597396837460868605514722418826321226053633148831329352969004055691080237056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2804979023278181174017648720909147598047400360798473085856197389320700874825384152240456646327090335622895702737593971888447039436992700565315766651085300435899390099456 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) + ((q11EdgeS000G025082E2LogUp - q11EdgeS000G025082E2LogDown) / q11EdgeS000G025082E2LogDown)) + ((q11EdgeS000G025082E2LogK : Rat) * L2.lo))) = N3.frac (-1972005324866) 1099511627776 := root129_rup_cert (-1972005324866 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G025082E2LogPositive.lo = N3.frac (-986002662455) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G025082E2LogPositive.hi = N3.frac (-986002662433) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1972005324910 : Int) * 549755813888 = (-986002662455 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) + ((q11EdgeS000G025082E2LogK : Rat) * L2.hi))) = q11EdgeS000G025082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1972005324866 : Int) * 549755813888 = (-986002662433 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G025082E2LogY * q11EdgeS000G025082E2LogP6) / ((1 : Rat) - (q11EdgeS000G025082E2LogY ^ 2))))) + ((q11EdgeS000G025082E2LogUp - q11EdgeS000G025082E2LogDown) / q11EdgeS000G025082E2LogDown)) + ((q11EdgeS000G025082E2LogK : Rat) * L2.lo))) = q11EdgeS000G025082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G025082E2LogValue : QI := ⟨((-986002662455 : Rat) / 549755813888), ((-986002662433 : Rat) / 549755813888)⟩
theorem q11EdgeS000G025082E2LogValue_exact : logI q11EdgeS000G025082E2LogArgument = q11EdgeS000G025082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G025082E2LogArgument q11EdgeS000G025082E2LogK q11EdgeS000G025082E2LogPositive q11EdgeS000G025082E2LogValue q11EdgeS000G025082E2LogK_exact q11EdgeS000G025082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E2LogArgument = N3.frac (4162486156169196914881031824025339487466001) (25019134805079167728249128057097050025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25019134805079167728249128057097050025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019134805079167728249128057097050024999999 rfl
  have hInt7 : (0 : Int) * 25019134805079167728249128057097050025000000 < (4162486156169196914881031824025339487466001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4162486156169196914881031824025339487466000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G025082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082E2LogPositive.lo = N3.frac (-986002662455) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G025082E2LogPositive.hi = N3.frac (-986002662433) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G025082E2LogValue.lo = N3.frac (-986002662455) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G025082E2LogValue.hi = N3.frac (-986002662433) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-986002662455 : Int) * 549755813888 = (-986002662455 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G025082E2LogPositive.lo = q11EdgeS000G025082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-986002662433 : Int) * 549755813888 = (-986002662433 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G025082E2LogPositive.hi = q11EdgeS000G025082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G025082E2AtanMagnitude : Rat := ((2027886421186607798249 : Rat) / 223970576050000000000)
def q11EdgeS000G025082E2AtanReduced : Rat := ((223970576050000000000 : Rat) / 2027886421186607798249)
def q11EdgeS000G025082E2AtanRatio : Rat := ((223970576050000000000 : Rat) / 2027886421186607798249)
def q11EdgeS000G025082E2AtanDown : Rat := ((121435919721 : Rat) / 1099511627776)
def q11EdgeS000G025082E2AtanUp : Rat := ((60717959861 : Rat) / 549755813888)
def q11EdgeS000G025082E2AtanIndex : Nat := 0
theorem q11EdgeS000G025082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G025082E2AtanArgument = q11EdgeS000G025082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G025082E2AtanArgument = N3.frac (2027886421186607798249) (223970576050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (0 : Int) * 223970576050000000000 ≤ (2027886421186607798249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2027886421186607798249 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G025082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G025082E2AtanMagnitude = N3.frac (2027886421186607798249) (223970576050000000000) := rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2027886421186607798249 : Int) * 223970576050000000000 = (2027886421186607798249 : Int) * 223970576050000000000 := rfl
  have hBridge11 : q11EdgeS000G025082E2AtanArgument = q11EdgeS000G025082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G025082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G025082E2AtanMagnitude = q11EdgeS000G025082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G025082E2AtanMagnitude = N3.frac (2027886421186607798249) (223970576050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt5 : (1 : Int) * 223970576050000000000 < (2027886421186607798249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1803915845136607798248 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G025082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (223970576050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 223970576050000000000 * (2027886421186607798249 : Int) = (223970576050000000000 : Int) * 1 * (2027886421186607798249 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G025082E2AtanMagnitude) = N3.frac (223970576050000000000) (2027886421186607798249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G025082E2AtanReduced = N3.frac (223970576050000000000) (2027886421186607798249) := rfl
  have hInt14 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (223970576050000000000 : Int) * 2027886421186607798249 = (223970576050000000000 : Int) * 2027886421186607798249 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G025082E2AtanMagnitude) = q11EdgeS000G025082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G025082E2AtanIndex_exact : atIdx q11EdgeS000G025082E2AtanReduced = q11EdgeS000G025082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G025082E2AtanReduced = N3.frac (223970576050000000000) (2027886421186607798249) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2027886421186607798249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2027886421186607798248 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (223970576050000000000 : Int) * 8 < (1 : Int) * 2027886421186607798249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236121812786607798248 rfl
  have hBridge13 : q11EdgeS000G025082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G025082E2AtanIndex]
theorem q11EdgeS000G025082E2AtanRatio_exact : (q11EdgeS000G025082E2AtanReduced - (q11EdgeS000G025082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G025082E2AtanReduced * ((q11EdgeS000G025082E2AtanIndex : Rat) / 4)) = q11EdgeS000G025082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G025082E2AtanReduced = N3.frac (223970576050000000000) (2027886421186607798249) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G025082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G025082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G025082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G025082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((223970576050000000000 : Int) * 1 - (0 : Int) * 2027886421186607798249) * (2027886421186607798249 : Int) = (223970576050000000000 : Int) * 2027886421186607798249 * 1 := rfl
  have hBridge16 : (q11EdgeS000G025082E2AtanReduced - ((q11EdgeS000G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (223970576050000000000) (2027886421186607798249) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (223970576050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2027886421186607798249 * 1 := rfl
  have hBridge22 : (q11EdgeS000G025082E2AtanReduced * ((q11EdgeS000G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G025082E2AtanReduced * ((q11EdgeS000G025082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (223970576050000000000 : Int) * 1 * (2027886421186607798249 : Int) = (223970576050000000000 : Int) * 2027886421186607798249 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082E2AtanReduced - ((q11EdgeS000G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082E2AtanReduced * ((q11EdgeS000G025082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (223970576050000000000) (2027886421186607798249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G025082E2AtanRatio = N3.frac (223970576050000000000) (2027886421186607798249) := rfl
  have hInt35 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2027886421186607798249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (223970576050000000000 : Int) * 2027886421186607798249 = (223970576050000000000 : Int) * 2027886421186607798249 := rfl
  have hBridge38 : ((q11EdgeS000G025082E2AtanReduced - ((q11EdgeS000G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G025082E2AtanReduced * ((q11EdgeS000G025082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G025082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G025082E2AtanDown_exact : rdn q11EdgeS000G025082E2AtanRatio = q11EdgeS000G025082E2AtanDown := by
  have hBridge1 : q11EdgeS000G025082E2AtanRatio = N3.frac (223970576050000000000) (2027886421186607798249) := rfl
  have hInt2 : 0 < (2027886421186607798249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121435919721 : Int) * 2027886421186607798249 ≤ (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141002216321871631471 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 < ((121435919721 : Int)+1) * 2027886421186607798249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1886884204864736166777 rfl
  have hBridge5 : (rdn q11EdgeS000G025082E2AtanRatio) = N3.frac (121435919721) 1099511627776 := root129_rdn_cert (121435919721 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121435919721 : Int) * 1099511627776 = (121435919721 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G025082E2AtanRatio) = q11EdgeS000G025082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G025082E2AtanUp_exact : rup q11EdgeS000G025082E2AtanRatio = q11EdgeS000G025082E2AtanUp := by
  have hBridge1 : q11EdgeS000G025082E2AtanRatio = N3.frac (223970576050000000000) (2027886421186607798249) := rfl
  have hInt2 : 0 < (2027886421186607798249 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121435919722 : Int)-1) * 2027886421186607798249 < (223970576050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141002216321871631470 rfl
  have hInt4 : (223970576050000000000 : Int) * 1099511627776 ≤ (121435919722 : Int) * 2027886421186607798249 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1886884204864736166778 rfl
  have hBridge5 : (rup q11EdgeS000G025082E2AtanRatio) = N3.frac (121435919722) 1099511627776 := root129_rup_cert (121435919722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G025082E2AtanUp = N3.frac (60717959861) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121435919722 : Int) * 549755813888 = (60717959861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G025082E2AtanRatio) = q11EdgeS000G025082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G025082E2AtanH0 : Rat := ((990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G025082E2AtanH1 : Rat := ((816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G025082E2AtanH2 : Rat := ((134872981424163601001852928316869614859792292374899270813960434893359174477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G025082E2AtanH3 : Rat := ((15925514852982808106425253192210149970074201812455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G025082E2AtanH4 : Rat := ((13165463872374554511307367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G025082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G025082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G025082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G025082E2AtanP1 : Rat := ((14746682598485156717841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G025082E2AtanP2 : Rat := ((217464647660464933860812718702702251687701281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G025082E2AtanP3 : Rat := ((3206882135440284087459868539718193473473031631031293494436011254321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G025082E2AtanP4 : Rat := ((47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G025082E2AtanP5 : Rat := ((697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G025082E2AtanP6 : Rat := ((10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G025082E2AtanH6_exact : hsum (-q11EdgeS000G025082E2AtanDown ^ 2) 6 0 = q11EdgeS000G025082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge8 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (-14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G025082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G025082E2AtanH5_exact : hsum (-q11EdgeS000G025082E2AtanDown ^ 2) 5 1 = q11EdgeS000G025082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge8 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (-14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14746682598485156717841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH6)) = q11EdgeS000G025082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E2AtanDown ^ 2) 5 0 q11EdgeS000G025082E2AtanH6 q11EdgeS000G025082E2AtanH5 q11EdgeS000G025082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c907ad47eb64afe : q11EdgeS000G025082E2AtanH4 = N3.frac (13165463872374554511307367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanH4_exact : hsum (-q11EdgeS000G025082E2AtanDown ^ 2) 4 2 = q11EdgeS000G025082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge8 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (-14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E2AtanH4 = N3.frac (13165463872374554511307367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c907ad47eb64afe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14746682598485156717841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14746682598485156717841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH5) = N3.frac (-14746682598485156717841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14746682598485156717841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13165463872374554511307367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH5)) = N3.frac (13165463872374554511307367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13165463872374554511307367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13165463872374554511307367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH5)) = q11EdgeS000G025082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E2AtanDown ^ 2) 4 1 q11EdgeS000G025082E2AtanH5 q11EdgeS000G025082E2AtanH4 q11EdgeS000G025082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b0c90a6728889540 : q11EdgeS000G025082E2AtanH3 = N3.frac (15925514852982808106425253192210149970074201812455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanH3_exact : hsum (-q11EdgeS000G025082E2AtanDown ^ 2) 3 3 = q11EdgeS000G025082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge8 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (-14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E2AtanH3 = N3.frac (15925514852982808106425253192210149970074201812455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0c90a6728889540
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E2AtanH4 = N3.frac (13165463872374554511307367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c907ad47eb64afe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14746682598485156717841 : Int) * (13165463872374554511307367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21571879665303427687897138238423320877293737183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH4) = N3.frac (-21571879665303427687897138238423320877293737183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21571879665303427687897138238423320877293737183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15925514852982808106425253192210149970074201812455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH4)) = N3.frac (15925514852982808106425253192210149970074201812455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15925514852982808106425253192210149970074201812455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15925514852982808106425253192210149970074201812455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH4)) = q11EdgeS000G025082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E2AtanDown ^ 2) 3 2 q11EdgeS000G025082E2AtanH4 q11EdgeS000G025082E2AtanH3 q11EdgeS000G025082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e1f4b970c88ef44e : q11EdgeS000G025082E2AtanH2 = N3.frac (134872981424163601001852928316869614859792292374899270813960434893359174477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanH2_exact : hsum (-q11EdgeS000G025082E2AtanDown ^ 2) 2 4 = q11EdgeS000G025082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge8 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (-14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E2AtanH2 = N3.frac (134872981424163601001852928316869614859792292374899270813960434893359174477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1f4b970c88ef44e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E2AtanH3 = N3.frac (15925514852982808106425253192210149970074201812455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b0c90a6728889540
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-14746682598485156717841 : Int) * (15925514852982808106425253192210149970074201812455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-234848512754398475212195848067022171784793536904677792280648521234509655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH3) = N3.frac (-234848512754398475212195848067022171784793536904677792280648521234509655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-234848512754398475212195848067022171784793536904677792280648521234509655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134872981424163601001852928316869614859792292374899270813960434893359174477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH3)) = N3.frac (134872981424163601001852928316869614859792292374899270813960434893359174477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134872981424163601001852928316869614859792292374899270813960434893359174477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134872981424163601001852928316869614859792292374899270813960434893359174477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH3)) = q11EdgeS000G025082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E2AtanDown ^ 2) 2 3 q11EdgeS000G025082E2AtanH3 q11EdgeS000G025082E2AtanH2 q11EdgeS000G025082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d04f3ec36fd116a8 : q11EdgeS000G025082E2AtanH1 = N3.frac (816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanH1_exact : hsum (-q11EdgeS000G025082E2AtanDown ^ 2) 1 5 = q11EdgeS000G025082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge8 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (-14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E2AtanH1 = N3.frac (816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d04f3ec36fd116a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E2AtanH2 = N3.frac (134872981424163601001852928316869614859792292374899270813960434893359174477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e1f4b970c88ef44e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14746682598485156717841 : Int) * (134872981424163601001852928316869614859792292374899270813960434893359174477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1988929048173525164592217318276401045349468318636373758882715222023496973138916759182406577744157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH2) = N3.frac (-1988929048173525164592217318276401045349468318636373758882715222023496973138916759182406577744157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1988929048173525164592217318276401045349468318636373758882715222023496973138916759182406577744157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH2)) = N3.frac (816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH2)) = q11EdgeS000G025082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E2AtanDown ^ 2) 1 4 q11EdgeS000G025082E2AtanH2 q11EdgeS000G025082E2AtanH1 q11EdgeS000G025082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5df8ca20d5c81dbc : q11EdgeS000G025082E2AtanH0 = N3.frac (990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanH0_exact : hsum (-q11EdgeS000G025082E2AtanDown ^ 2) 0 6 = q11EdgeS000G025082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge8 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (-14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G025082E2AtanH0 = N3.frac (990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5df8ca20d5c81dbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G025082E2AtanH1 = N3.frac (816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d04f3ec36fd116a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-14746682598485156717841 : Int) * (816388221685029806228306704920448360985992836151402195152962873345484103506129861481293183737349289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4013005994110290503578347421243692773258687030149546761174383577218087499212766555183536993058723178062076853618878321683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH1) = N3.frac (-4013005994110290503578347421243692773258687030149546761174383577218087499212766555183536993058723178062076853618878321683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4013005994110290503578347421243692773258687030149546761174383577218087499212766555183536993058723178062076853618878321683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH1)) = N3.frac (990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G025082E2AtanDown ^ 2)) * q11EdgeS000G025082E2AtanH1)) = q11EdgeS000G025082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G025082E2AtanDown ^ 2) 0 5 q11EdgeS000G025082E2AtanH1 q11EdgeS000G025082E2AtanH0 q11EdgeS000G025082E2AtanH1_exact hBridge33
theorem q11EdgeS000G025082E2AtanP0_exact : (q11EdgeS000G025082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G025082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G025082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G025082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6638176563eca856 : q11EdgeS000G025082E2AtanP1 = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanP1_exact : (q11EdgeS000G025082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G025082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G025082E2AtanP1 = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6638176563eca856
  have hBridge2 : q11EdgeS000G025082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge10 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14746682598485156717841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E2AtanP0 * (q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14746682598485156717841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14746682598485156717841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E2AtanP0 * (q11EdgeS000G025082E2AtanDown ^ 2)) = q11EdgeS000G025082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2AtanDown ^ 2) 0 q11EdgeS000G025082E2AtanP0 q11EdgeS000G025082E2AtanP1 q11EdgeS000G025082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8754fb4c6dc41666 : q11EdgeS000G025082E2AtanP2 = N3.frac (217464647660464933860812718702702251687701281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanP2_exact : (q11EdgeS000G025082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G025082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G025082E2AtanP2 = N3.frac (217464647660464933860812718702702251687701281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8754fb4c6dc41666
  have hBridge2 : q11EdgeS000G025082E2AtanP1 = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6638176563eca856
  have hBridge3 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge10 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14746682598485156717841 : Int) * (14746682598485156717841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (217464647660464933860812718702702251687701281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E2AtanP1 * (q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (217464647660464933860812718702702251687701281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217464647660464933860812718702702251687701281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (217464647660464933860812718702702251687701281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E2AtanP1 * (q11EdgeS000G025082E2AtanDown ^ 2)) = q11EdgeS000G025082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2AtanDown ^ 2) 1 q11EdgeS000G025082E2AtanP1 q11EdgeS000G025082E2AtanP2 q11EdgeS000G025082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c3746fdc25142b2 : q11EdgeS000G025082E2AtanP3 = N3.frac (3206882135440284087459868539718193473473031631031293494436011254321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanP3_exact : (q11EdgeS000G025082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G025082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G025082E2AtanP3 = N3.frac (3206882135440284087459868539718193473473031631031293494436011254321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c3746fdc25142b2
  have hBridge2 : q11EdgeS000G025082E2AtanP2 = N3.frac (217464647660464933860812718702702251687701281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8754fb4c6dc41666
  have hBridge3 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge10 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217464647660464933860812718702702251687701281 : Int) * (14746682598485156717841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3206882135440284087459868539718193473473031631031293494436011254321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E2AtanP2 * (q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (3206882135440284087459868539718193473473031631031293494436011254321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3206882135440284087459868539718193473473031631031293494436011254321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3206882135440284087459868539718193473473031631031293494436011254321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E2AtanP2 * (q11EdgeS000G025082E2AtanDown ^ 2)) = q11EdgeS000G025082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2AtanDown ^ 2) 2 q11EdgeS000G025082E2AtanP2 q11EdgeS000G025082E2AtanP3 q11EdgeS000G025082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ee993fb420f69ac : q11EdgeS000G025082E2AtanP4 = N3.frac (47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanP4_exact : (q11EdgeS000G025082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G025082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G025082E2AtanP4 = N3.frac (47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ee993fb420f69ac
  have hBridge2 : q11EdgeS000G025082E2AtanP3 = N3.frac (3206882135440284087459868539718193473473031631031293494436011254321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c3746fdc25142b2
  have hBridge3 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge10 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3206882135440284087459868539718193473473031631031293494436011254321 : Int) * (14746682598485156717841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E2AtanP3 * (q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E2AtanP3 * (q11EdgeS000G025082E2AtanDown ^ 2)) = q11EdgeS000G025082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2AtanDown ^ 2) 3 q11EdgeS000G025082E2AtanP3 q11EdgeS000G025082E2AtanP4 q11EdgeS000G025082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0cc6aaa0b171dcd4 : q11EdgeS000G025082E2AtanP5 = N3.frac (697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanP5_exact : (q11EdgeS000G025082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G025082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G025082E2AtanP5 = N3.frac (697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cc6aaa0b171dcd4
  have hBridge2 : q11EdgeS000G025082E2AtanP4 = N3.frac (47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ee993fb420f69ac
  have hBridge3 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge10 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47290872982090156832053898871354605126796942468296735893169254266348993821500113889040961 : Int) * (14746682598485156717841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E2AtanP4 * (q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E2AtanP4 * (q11EdgeS000G025082E2AtanDown ^ 2)) = q11EdgeS000G025082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2AtanDown ^ 2) 4 q11EdgeS000G025082E2AtanP4 q11EdgeS000G025082E2AtanP5 q11EdgeS000G025082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_87e6be4d155f7b34 : q11EdgeS000G025082E2AtanP6 = N3.frac (10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanP6_exact : (q11EdgeS000G025082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G025082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G025082E2AtanP6 = N3.frac (10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_87e6be4d155f7b34
  have hBridge2 : q11EdgeS000G025082E2AtanP5 = N3.frac (697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0cc6aaa0b171dcd4
  have hBridge3 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121435919721 : Int) * (121435919721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14746682598485156717841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G025082E2AtanDown ^ 2) = (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanDown) := pow_two q11EdgeS000G025082E2AtanDown
  have hBridge10 : (q11EdgeS000G025082E2AtanDown ^ 2) = N3.frac (14746682598485156717841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (697383493672160766142166523548849007949731789493796038141193978541789577193680711999230225561311488697968485201 : Int) * (14746682598485156717841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G025082E2AtanP5 * (q11EdgeS000G025082E2AtanDown ^ 2)) = N3.frac (10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G025082E2AtanP5 * (q11EdgeS000G025082E2AtanDown ^ 2)) = q11EdgeS000G025082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G025082E2AtanDown ^ 2) 5 q11EdgeS000G025082E2AtanP5 q11EdgeS000G025082E2AtanP6 q11EdgeS000G025082E2AtanP5_exact hBridge19
def q11EdgeS000G025082E2AtanSeries : QI := ⟨((1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Rat) / (5005 * 2 ^ 520)), ((1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G025082E2AtanShifted : QI := ⟨((1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Rat) / (5005 * 2 ^ 520)), ((1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G025082E2AtanPositive : QI := ⟨((478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G025082E2AtanValue : QI := ⟨((401540772289 : Rat) / 274877906944), ((803081544579 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a790c03b48286553 : q11EdgeS000G025082E2AtanSeries.lo = N3.frac (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6f2d8f12e8dff7c : q11EdgeS000G025082E2AtanSeries.hi = N3.frac (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanSeries_exact : atser q11EdgeS000G025082E2AtanRatio = q11EdgeS000G025082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G025082E2AtanRatio q11EdgeS000G025082E2AtanDown q11EdgeS000G025082E2AtanUp q11EdgeS000G025082E2AtanH0 q11EdgeS000G025082E2AtanP6 q11EdgeS000G025082E2AtanSeries
    q11EdgeS000G025082E2AtanDown_exact q11EdgeS000G025082E2AtanUp_exact q11EdgeS000G025082E2AtanH0_exact q11EdgeS000G025082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E2AtanDown = N3.frac (121435919721) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G025082E2AtanUp = N3.frac (60717959861) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G025082E2AtanH0 = N3.frac (990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5df8ca20d5c81dbc
  have hBridge7 : q11EdgeS000G025082E2AtanP6 = N3.frac (10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_87e6be4d155f7b34
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121435919721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121435919721 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G025082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (121435919721 : Int) * (990153197069349516513950533799915878843678043209101505678629468690931246977271093377229924019794341924760644355888906628077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (120240164150805020357078260799091681739814049163510819660130273785256809868662316407011187822626675320905258230141957018881623376606517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanH0) = N3.frac (120240164150805020357078260799091681739814049163510819660130273785256809868662316407011187822626675320905258230141957018881623376606517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121435919721 : Int) * (10284093030606036573993509976611994338619698259025742056325159123001064694946076245737047398480261433991653522434159189042571741171041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1248858295667970253377465753894866732070328167732293476024355483533308056892999069401269156357420924901302777734361427788708204812229725405999561 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanP6) = N3.frac (1248858295667970253377465753894866732070328167732293476024355483533308056892999069401269156357420924901302777734361427788708204812229725405999561) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1248858295667970253377465753894866732070328167732293476024355483533308056892999069401269156357420924901302777734361427788708204812229725405999561 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1248858295667970253377465753894866732070328167732293476024355483533308056892999069401269156357420924901302777734361427788708204812229725405999561 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanP6) / (13 : Rat)) = N3.frac (1248858295667970253377465753894866732070328167732293476024355483533308056892999069401269156357420924901302777734361427788708204812229725405999561) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((120240164150805020357078260799091681739814049163510819660130273785256809868662316407011187822626675320905258230141957018881623376606517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1248858295667970253377465753894866732070328167732293476024355483533308056892999069401269156357420924901302777734361427788708204812229725405999561 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanH0) - ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanP6) / (13 : Rat))) = N3.frac (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((120240164150805020357078260799091681739814049163510819660130273785256809868662316407011187822626675320905258230141957018881623376606517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1248858295667970253377465753894866732070328167732293476024355483533308056892999069401269156357420924901302777734361427788708204812229725405999561 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1889698706956404461283312234369117972831117276045931721931739376589418241219957910884454845981678014847466328661648313254150953765111915576974756016512052567881 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanH0) + ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanP6) / (13 : Rat))) = N3.frac (1889698706956404461283312234369117972831117276045931721931739376589418241219957910884454845981678014847466328661648313254150953765111915576974756016512052567881) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60717959861 : Int) * 1099511627776 - (121435919721 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G025082E2AtanUp - q11EdgeS000G025082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1889698706956404461283312234369117972831117276045931721931739376589418241219957910884454845981678014847466328661648313254150953765111915576974756016512052567881 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanH0) + ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G025082E2AtanUp - q11EdgeS000G025082E2AtanDown)) = N3.frac (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G025082E2AtanSeries.lo = N3.frac (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a790c03b48286553
  have hBridge52 : q11EdgeS000G025082E2AtanSeries.hi = N3.frac (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f2d8f12e8dff7c
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanH0) - ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanP6) / (13 : Rat))) = q11EdgeS000G025082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanH0) + ((q11EdgeS000G025082E2AtanDown * q11EdgeS000G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G025082E2AtanUp - q11EdgeS000G025082E2AtanDown)) = q11EdgeS000G025082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4660930461cf11ff : q11EdgeS000G025082E2AtanShifted.lo = N3.frac (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e73fbb5afb77bb1 : q11EdgeS000G025082E2AtanShifted.hi = N3.frac (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanShifted_exact : atanS q11EdgeS000G025082E2AtanReduced = q11EdgeS000G025082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G025082E2AtanReduced q11EdgeS000G025082E2AtanRatio q11EdgeS000G025082E2AtanIndex q11EdgeS000G025082E2AtanSeries q11EdgeS000G025082E2AtanShifted
    q11EdgeS000G025082E2AtanIndex_exact q11EdgeS000G025082E2AtanRatio_exact q11EdgeS000G025082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E2AtanSeries.lo = N3.frac (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a790c03b48286553
  have hBridge5 : q11EdgeS000G025082E2AtanSeries.hi = N3.frac (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f2d8f12e8dff7c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G025082E2AtanSeries.lo) = N3.frac (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G025082E2AtanSeries.hi) = N3.frac (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G025082E2AtanShifted.lo = N3.frac (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4660930461cf11ff
  have hBridge17 : q11EdgeS000G025082E2AtanShifted.hi = N3.frac (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e73fbb5afb77bb1
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G025082E2AtanSeries.lo) = q11EdgeS000G025082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G025082E2AtanSeries.hi) = q11EdgeS000G025082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G025082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d3951aa7632db719 : q11EdgeS000G025082E2AtanPositive.lo = N3.frac (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0664f16c03f6fc8a : q11EdgeS000G025082E2AtanPositive.hi = N3.frac (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G025082E2AtanPositive_exact : atanP q11EdgeS000G025082E2AtanMagnitude = q11EdgeS000G025082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G025082E2AtanMagnitude q11EdgeS000G025082E2AtanReduced q11EdgeS000G025082E2AtanShifted q11EdgeS000G025082E2AtanPositive
    q11EdgeS000G025082E2AtanReduced_exact q11EdgeS000G025082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E2AtanMagnitude = N3.frac (2027886421186607798249) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (1 : Int) * 223970576050000000000 < (2027886421186607798249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1803915845136607798248 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G025082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G025082E2AtanShifted.lo = N3.frac (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4660930461cf11ff
  have hBridge24 : q11EdgeS000G025082E2AtanShifted.hi = N3.frac (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e73fbb5afb77bb1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1889698706972028812777643775487182866966232073406203455635777557199468321802882896437247772910380146893299105977303247044413593912703632695249593884470034898761 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082E2AtanShifted.hi) = N3.frac (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1889698706955442840395647897274017324200618228662237569242585510612879487497637263680647236698239037597071114549474310115295495465714610259269339127949432905911 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082E2AtanShifted.lo) = N3.frac (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G025082E2AtanPositive.lo = N3.frac (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3951aa7632db719
  have hBridge46 : q11EdgeS000G025082E2AtanPositive.hi = N3.frac (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0664f16c03f6fc8a
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G025082E2AtanShifted.hi) = q11EdgeS000G025082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G025082E2AtanShifted.lo) = q11EdgeS000G025082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G025082E2AtanValue_exact : atanI q11EdgeS000G025082E2AtanArgument = q11EdgeS000G025082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G025082E2AtanArgument q11EdgeS000G025082E2AtanMagnitude q11EdgeS000G025082E2AtanPositive q11EdgeS000G025082E2AtanValue
    q11EdgeS000G025082E2AtanMagnitude_exact q11EdgeS000G025082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E2AtanArgument = N3.frac (2027886421186607798249) (223970576050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (223970576050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223970576049999999999 rfl
  have hInt7 : (0 : Int) * 223970576050000000000 ≤ (2027886421186607798249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2027886421186607798249 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G025082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G025082E2AtanPositive.lo = N3.frac (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3951aa7632db719
  have hBridge10 : q11EdgeS000G025082E2AtanPositive.hi = N3.frac (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0664f16c03f6fc8a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1606163089156 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 282567521362885474143994118813369206902147180558052559998611087915595166794759750960516346781028017641758827019021526047297184951366597479791178232905496568901416527748661248 rfl
  have hInt13 : (478654034847415671822091338984047009618624116605883719386875140709210389782455934170451664280277145115927048664473467593390746123175531434967774503712656492896905330934624923 : Int) * 1099511627776 < ((1606163089156 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45098878487518327044326169839073468234738688250858225428666378030827826225348171983298989460794988489044930062147237060725462428876530364847007378791041031098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G025082E2AtanPositive.lo) = N3.frac (1606163089156) 1099511627776 := root129_rdn_cert (1606163089156 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1606163089158 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302734174842320956155735105258192207567703913853123369571000512271859597316134872501206270242980149015496076528419879499935527775064691595239845321781600447319828135344603135 rfl
  have hInt17 : (478654034847732024141196328206297944158882998718243182487771515521901733914694205059536664228672002153441001280814207550213551881523518165012516012794822334925615362997013861 : Int) * 1099511627776 ≤ (1606163089158 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24932225008082845032585183394250467569181954955787415856276953674563395703973050442609065998842857115307680552748883608087119605178436249398340289914937152680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G025082E2AtanPositive.hi) = N3.frac (1606163089158) 1099511627776 := root129_rup_cert (1606163089158 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G025082E2AtanValue.lo = N3.frac (401540772289) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G025082E2AtanValue.hi = N3.frac (803081544579) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606163089156 : Int) * 274877906944 = (401540772289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G025082E2AtanPositive.lo) = q11EdgeS000G025082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606163089158 : Int) * 549755813888 = (803081544579 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G025082E2AtanPositive.hi) = q11EdgeS000G025082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G025082E2 : EV := ⟨⟨((-773594572609 : Rat) / 1099511627776), ((-773594572599 : Rat) / 1099511627776)⟩, ⟨((-986002662455 : Rat) / 1099511627776), ((-986002662433 : Rat) / 1099511627776)⟩, ⟨((401540772289 : Rat) / 274877906944), ((803081544579 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G025082E2AtU_exact : edge q11EdgeS000G025082E2U q11EdgeS000G025082Y = q11EdgeS000G025082E2 := by
  refine q11Edge082_exact q11EdgeS000G025082E2U q11EdgeS000G025082Y q11EdgeS000G025082E2LogArgument q11EdgeS000G025082E2AtanArgument q11EdgeS000G025082E2LogValue q11EdgeS000G025082E2AtanValue q11EdgeS000G025082E2
    q11EdgeS000G025082E2LogArgument_exact q11EdgeS000G025082E2AtanArgument_exact q11EdgeS000G025082E2LogValue_exact q11EdgeS000G025082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G025082E2U = N3.frac (2027886421186607798249) (5001913114507205005000) := rfl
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
  have hInt18 : (0 : Int) * 5001913114507205005000 ≤ (2027886421186607798249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2027886421186607798249 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G025082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000382622901441001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000382622901441000 rfl
  have hInt22 : (0 : Int) * 1000382622901441001 ≤ (44794115210000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44794115210000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G025082E2LogValue.lo = N3.frac (-986002662455) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G025082E2LogValue.hi = N3.frac (-986002662433) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-986002662455 : Int) * (1099511627776 : Int) = (-986002662455 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.lo) = N3.frac (-986002662455) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-986002662433 : Int) * (1099511627776 : Int) = (-986002662433 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.hi) = N3.frac (-986002662433) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G025082E2AtanValue.lo = N3.frac (401540772289) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G025082E2AtanValue.hi = N3.frac (803081544579) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-986002662455 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2085514290231 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2085514290231) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2027886421186607798249 : Int) * (-2085514290231 : Int) * (5499661630525938855127684218880000 : Int) = (-4229186110350071083167832879605519 : Int) * 5001913114507205005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.lo) - (1 : Rat))) = N3.frac (-4229186110350071083167832879605519) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44794115210000000 : Int) * (401540772289 : Int) * (2148305324424194865284251648 : Int) = (140520809495514386060078125 : Int) * 1000382622901441001 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G025082Y * q11EdgeS000G025082E2AtanValue.lo) = N3.frac (140520809495514386060078125) (2148305324424194865284251648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148305324424194865284251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4229186110350071083167832879605519 : Int) * 2148305324424194865284251648 + (140520809495514386060078125 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-3869452838041554254854032879605519 : Int) * 5499661630525938855127684218880000 * 2148305324424194865284251648 := rfl
  have hBridge57 : ((q11EdgeS000G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E2AtanValue.lo)) = N3.frac (-3869452838041554254854032879605519) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-986002662433 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2085514290209 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2085514290209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001913114507205005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2027886421186607798249 : Int) * (-2085514290209 : Int) * (5499661630525938855127684218880000 : Int) = (-4229186110305457581901727508044041 : Int) * 5001913114507205005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4229186110305457581901727508044041) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000382622901441001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44794115210000000 : Int) * (803081544579 : Int) * (4296610648848389730568503296 : Int) = (281041618991378726145234375 : Int) * 1000382622901441001 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G025082Y * q11EdgeS000G025082E2AtanValue.hi) = N3.frac (281041618991378726145234375) (4296610648848389730568503296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296610648848389730568503296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5499661630525938855127684218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4229186110305457581901727508044041 : Int) * 4296610648848389730568503296 + (281041618991378726145234375 : Int) * 5499661630525938855127684218880000) * (5499661630525938855127684218880000 : Int) = (-3869452837996492812435827508044041 : Int) * 5499661630525938855127684218880000 * 4296610648848389730568503296 := rfl
  have hBridge77 : ((q11EdgeS000G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E2AtanValue.hi)) = N3.frac (-3869452837996492812435827508044041) (5499661630525938855127684218880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-773594572609 : Int) * 5499661630525938855127684218880000 ≤ (-3869452838041554254854032879605519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3297521837391200695098780214624256 rfl
  have hInt80 : (-3869452838041554254854032879605519 : Int) * 1099511627776 < ((-773594572609 : Int)+1) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2202139793134738160028904004255743 rfl
  have hBridge81 : (rdn ((q11EdgeS000G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E2AtanValue.lo))) = N3.frac (-773594572609) 1099511627776 := root129_rdn_cert (-773594572609 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5499661630525938855127684218880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-773594572599 : Int)-1) * 5499661630525938855127684218880000 < (-3869452837996492812435827508044041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3346147065833232821177196881117183 rfl
  have hInt84 : (-3869452837996492812435827508044041 : Int) * 1099511627776 ≤ (-773594572599 : Int) * 5499661630525938855127684218880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2153514564692706033950487337762816 rfl
  have hBridge85 : (rup ((q11EdgeS000G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E2AtanValue.hi))) = N3.frac (-773594572599) 1099511627776 := root129_rup_cert (-773594572599 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G025082E2.g.lo = N3.frac (-773594572609) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-773594572609 : Int) * 1099511627776 = (-773594572609 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E2AtanValue.lo))) = q11EdgeS000G025082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G025082E2.g.hi = N3.frac (-773594572599) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-773594572599 : Int) * 1099511627776 = (-773594572599 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G025082Y * q11EdgeS000G025082E2AtanValue.hi))) = q11EdgeS000G025082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G025082E2.l.lo = N3.frac (-986002662455) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-986002662455 : Int) * 1099511627776 = (-986002662455 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.lo) = q11EdgeS000G025082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G025082E2.l.hi = N3.frac (-986002662433) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-986002662433 : Int) * 1099511627776 = (-986002662433 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G025082E2LogValue.hi) = q11EdgeS000G025082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G025082E2.a.lo = N3.frac (401540772289) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (401540772289 : Int) * 274877906944 = (401540772289 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G025082E2AtanValue.lo = q11EdgeS000G025082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G025082E2.a.hi = N3.frac (803081544579) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (803081544579 : Int) * 549755813888 = (803081544579 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G025082E2AtanValue.hi = q11EdgeS000G025082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G025082E2_exact : edge (q11EdgeS000G025082X - 2) q11EdgeS000G025082Y = q11EdgeS000G025082E2 := by
  rw [q11EdgeS000G025082E2U_exact]
  exact q11EdgeS000G025082E2AtU_exact

end Li2Lean.P0.Q11Data
end
